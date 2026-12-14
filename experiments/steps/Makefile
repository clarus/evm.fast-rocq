CXXFLAGS = -Wall -Wextra -Wpedantic -O3 -std=c++20

run: runner.cpp blocks.o
	$(CXX) $(CXXFLAGS) -o $@ $^

reuse: runner.cpp blocks.o reuse.hpp
	$(CXX) $(CXXFLAGS) -DREUSE -o $@ runner.cpp blocks.o

pair: runner.cpp blocks.o reuse.hpp
	$(CXX) $(CXXFLAGS) -DREUSE -DPAIR -o $@ runner.cpp blocks.o

blocks.o: blocks.S
	$(CC) -c -o $@ $<

blocks.S blocks.tsv layout.tsv io.tsv &: blocks.py layout.py ../../submission/rom.bin
	python3 blocks.py

check: run
	python3 calibrate.py
