#pragma once
#include "rules.hpp"
// CMA-ES on [0,1]^n.
static double gauss(Rng& r) { return std::sqrt(-2 * std::log(1 - r.u())) * std::cos(2 * M_PI * r.u()); }
struct Cma {
    int n, lam, mu; double sigma, cc, cs, c1, cmu, damps, chi, mueff;
    std::vector<double> w, mean, pc, ps, D; std::vector<std::vector<double>> C, B;
    Rng rng; int gen = 0;
    Cma(std::vector<double> m, double s, int lambda, uint64_t seed) : n(m.size()), lam(lambda), mu(lambda / 2), sigma(s), mean(m), rng(seed) {
        double sw = 0, sq = 0;
        for (int i = 0; i < mu; i++) { w.push_back(std::log(mu + .5) - std::log(i + 1.)); sw += w[i]; }
        for (auto& v : w) { v /= sw; sq += v * v; }
        mueff = 1 / sq;
        cc = (4 + mueff / n) / (n + 4 + 2 * mueff / n); cs = (mueff + 2) / (n + mueff + 5);
        c1 = 2 / ((n + 1.3) * (n + 1.3) + mueff);
        cmu = std::min(1 - c1, 2 * (mueff - 2 + 1 / mueff) / ((n + 2.) * (n + 2.) + mueff));
        damps = 1 + 2 * std::max(0., std::sqrt((mueff - 1) / (n + 1)) - 1) + cs;
        chi = std::sqrt(double(n)) * (1 - 1. / (4 * n) + 1. / (21. * n * n));
        pc.assign(n, 0); ps.assign(n, 0); D.assign(n, 1);
        C.assign(n, std::vector<double>(n, 0)); for (int i = 0; i < n; i++) C[i][i] = 1; B = C;
    }
    void eigen() {  // cyclic Jacobi
        auto A = C; B.assign(n, std::vector<double>(n, 0)); for (int i = 0; i < n; i++) B[i][i] = 1;
        for (int sweep = 0; sweep < 12; sweep++) {
            double off = 0; for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) off += A[i][j] * A[i][j];
            if (off < 1e-16) break;
            for (int p = 0; p < n; p++) for (int q = p + 1; q < n; q++) {
                if (std::fabs(A[p][q]) < 1e-14) continue;
                double th = (A[q][q] - A[p][p]) / (2 * A[p][q]), t = (th >= 0 ? 1 : -1) / (std::fabs(th) + std::sqrt(th * th + 1));
                double c = 1 / std::sqrt(t * t + 1), s = t * c;
                for (int k = 0; k < n; k++) { double a = A[k][p], b = A[k][q]; A[k][p] = c * a - s * b; A[k][q] = s * a + c * b; }
                for (int k = 0; k < n; k++) { double a = A[p][k], b = A[q][k]; A[p][k] = c * a - s * b; A[q][k] = s * a + c * b; }
                for (int k = 0; k < n; k++) { double a = B[k][p], b = B[k][q]; B[k][p] = c * a - s * b; B[k][q] = s * a + c * b; }
            }
        }
        for (int i = 0; i < n; i++) D[i] = std::sqrt(std::max(1e-14, A[i][i]));
    }
    std::vector<std::vector<double>> ask() {
        std::vector<std::vector<double>> X(lam, std::vector<double>(n));
        std::vector<double> z(n);
        for (auto& x : X) {
            for (int i = 0; i < n; i++) z[i] = D[i] * gauss(rng);
            for (int i = 0; i < n; i++) { double y = 0; for (int j = 0; j < n; j++) y += B[i][j] * z[j]; x[i] = mean[i] + sigma * y; }
        }
        return X;
    }
    void tell(const std::vector<std::vector<double>>& X, const std::vector<double>& f) {
        std::vector<int> id(lam); for (int i = 0; i < lam; i++) id[i] = i;
        std::sort(id.begin(), id.end(), [&](int a, int b) { return f[a] < f[b]; });
        auto old = mean;
        for (int i = 0; i < n; i++) { mean[i] = 0; for (int k = 0; k < mu; k++) mean[i] += w[k] * X[id[k]][i]; }
        std::vector<double> y(n), t(n);
        for (int i = 0; i < n; i++) y[i] = (mean[i] - old[i]) / sigma;
        for (int j = 0; j < n; j++) { t[j] = 0; for (int i = 0; i < n; i++) t[j] += B[i][j] * y[i]; t[j] /= D[j]; }
        double norm = 0, a = std::sqrt(cs * (2 - cs) * mueff);
        for (int i = 0; i < n; i++) { double v = 0; for (int j = 0; j < n; j++) v += B[i][j] * t[j]; ps[i] = (1 - cs) * ps[i] + a * v; norm += ps[i] * ps[i]; }
        norm = std::sqrt(norm); gen++;
        bool h = norm / std::sqrt(1 - std::pow(1 - cs, 2. * gen)) / chi < 1.4 + 2. / (n + 1);
        double b = std::sqrt(cc * (2 - cc) * mueff);
        for (int i = 0; i < n; i++) pc[i] = (1 - cc) * pc[i] + (h ? b * y[i] : 0);
        for (int i = 0; i < n; i++) for (int j = 0; j <= i; j++) {
            double v = (1 - c1 - cmu) * C[i][j] + c1 * (pc[i] * pc[j] + (h ? 0 : cc * (2 - cc) * C[i][j]));
            for (int k = 0; k < mu; k++) v += cmu * w[k] * (X[id[k]][i] - old[i]) * (X[id[k]][j] - old[j]) / (sigma * sigma);
            C[i][j] = C[j][i] = v;
        }
        sigma *= std::exp(std::min(1.0, (cs / damps) * (norm / chi - 1)));
        sigma = std::min(sigma, 0.5);
        if (gen % std::max(1, int(1 / (c1 + cmu) / n / 10)) == 0) eigen();
    }
};

