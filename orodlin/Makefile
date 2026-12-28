CXXFLAGS = -std=c++17 -O3 -march=native -Wall -pthread
all: bin/osim bin/casino bin/curve bin/arena
bin/osim: sim/main.cpp sim/*.hpp sim/*.inc
	@mkdir -p bin
	$(CXX) $(CXXFLAGS) -o $@ $<
bin/%: sim/%.cpp sim/*.hpp sim/*.inc
	@mkdir -p bin
	$(CXX) $(CXXFLAGS) -o $@ $<
clean:
	rm -rf bin
