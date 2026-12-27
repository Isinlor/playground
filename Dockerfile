FROM node:22-slim AS base
RUN corepack enable
WORKDIR /app

FROM base AS build
COPY pnpm-workspace.yaml pnpm-lock.yaml package.json ./
COPY packages/shared/package.json packages/shared/
COPY apps/server/package.json apps/server/
COPY apps/web/package.json apps/web/
RUN pnpm install --frozen-lockfile --filter '!@orodlin/e2e'
COPY . .
RUN pnpm build

FROM base AS runtime
ENV NODE_ENV=production
COPY --from=build /app/pnpm-workspace.yaml /app/pnpm-lock.yaml /app/package.json ./
COPY --from=build /app/packages/shared packages/shared
COPY --from=build /app/apps/server apps/server
RUN rm -rf node_modules packages/shared/node_modules apps/server/node_modules \
  && pnpm install --frozen-lockfile --prod --filter @orodlin/server...
COPY --from=build /app/apps/web/dist apps/web/dist
ENV WEB_DIST=/app/apps/web/dist UPLOAD_DIR=/data/uploads
RUN mkdir -p /data/uploads && chown -R node:node /data
USER node
VOLUME /data/uploads
EXPOSE 3000
WORKDIR /app/apps/server
CMD ["sh", "-c", "node --import tsx src/cli.ts migrate && node --import tsx src/cli.ts seed && exec node --import tsx src/main.ts"]
