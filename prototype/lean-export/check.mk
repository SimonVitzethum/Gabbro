# Checks the modules below Prog in Lean, each after those it imports.
S := $(shell find Prog -name '*.lean')
all: $(S:.lean=.olean)
deps.mk: $(S)
	@for f in $(S); do echo "$${f%.lean}.olean: Gab.olean $$(sed -n 's/^import \(Prog.*\)/\1/p' $$f | sed 's,[«»],,g' | sed 's,[.],/,g' | sed 's/$$/.olean/' | tr '\n' ' ')"; done > $@
-include deps.mk
%.olean: %.lean
	@LEAN_PATH=. timeout 600 lean -DmaxRecDepth=1000000 -DmaxHeartbeats=0 -s 1000000 -Dlinter.unusedVariables=false -o $@.new $< > $*.txt 2>&1 && mv $@.new $@ || { echo "$<: $$(grep -c error: $*.txt) errors"; grep -A6 error: $*.txt | head -c 1200; exit 1; }
