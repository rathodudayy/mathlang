# MathLang Phase 0 Makefile stub
# Run legacy red-team regression suite against untouched baseline gps_kernel.c.

CC ?= gcc
CFLAGS := -std=c11 -Wall -Wextra -Wpedantic -Werror

.PHONY: all check-abi legacy-test phase-status

all: check-abi phase-status

check-abi:
	$(CC) $(CFLAGS) -fsyntax-only -Ikernel/include kernel/include/mathv_abi.h

legacy-test:
	node tests/legacy_exploits/run_exploits.js

phase-status:
	@echo "MathLang Phase 0 active (specs, ABI header, legacy exploit suite). Phase 1-4 gated behind M0 sign-off."
