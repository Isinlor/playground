CXXFLAGS ?= -O3 -march=native -std=c++17 -Wall -pthread
bin/vsim: sim/main.cpp sim/world.hpp sim/combat.hpp sim/thieves.hpp sim/rules.hpp
	mkdir -p bin && $(CXX) $(CXXFLAGS) -o $@ sim/main.cpp
clean:
	rm -rf bin
.PHONY: clean
