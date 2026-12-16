ZIGOLEAN_ROOT ?= ../zigolean
PYTHON ?= python3.12

.PHONY: wheel smoke lean-check dist clean

wheel:
	ZIGOLEAN_ROOT="$(ZIGOLEAN_ROOT)" PYTHON="$(PYTHON)" scripts/build-wheel.sh

smoke:
	ZIGOLEAN_ROOT="$(ZIGOLEAN_ROOT)" PYTHON="$(PYTHON)" scripts/check-wheel.sh

lean-check:
	ZIGOLEAN_ROOT="$(ZIGOLEAN_ROOT)" scripts/check-lean.sh

dist: wheel
	@echo "Wheel written under dist/; publish with: twine upload dist/zjson-*.whl"

clean:
	rm -rf dist build *.egg-info
