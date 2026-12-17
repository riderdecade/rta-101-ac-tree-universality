# Input format and examples

[English](../README.md) · [中文](../README.zh-CN.md)

An automaton is one UTF-8 JSON object. The [four-state example](../examples/relabel.json) uses every rule form.

```json
{
  "alphabet": {"a": 0, "f": 2},
  "ac": ["f"],
  "states": ["p", "q", "r", "s"],
  "final": ["p"],
  "rules": [
    {"symbol": "a", "input": [], "output": "p"},
    {"symbol": "f", "input": ["p", "p"], "output": ["q", "r"]},
    {"symbol": "f", "input": ["q", "r"], "output": "s"},
    {"epsilon": ["s", "p"]}
  ]
}
```

- `alphabet` maps each symbol name to a nonnegative integer arity. The state and symbol names are disjoint nonempty strings.
- `ac` lists designated binary symbols. All other symbols keep their argument order.
- `states` lists states and `final` lists the accepting subset. Either may be empty. Empty signatures and signatures without constants have no ground terms.
- `rules` is a list. A string output contracts a node to that state. An array output of the same arity changes the argument states and preserves the symbol. An `epsilon` pair changes the first state into the second. Input arrays must match the symbol arity. Repeated states, repeated rules, cycles and nondeterministic choices are allowed.
- All five fields are required. The CLI rejects duplicate object keys, additional fields and unknown symbols or states.

A ground term is an array starting with its symbol followed by its children. A constant is a one-element array. States are never valid input terms. The `--term` option reads a **file** with one such term.

```sh
python -m solver examples/regroup.json
python -m solver examples/missing-four.json
python -m solver examples/regroup.json --term examples/four.term.json
python -m solver examples/missing-four.json --term examples/four.term.json
```

In [regroup.json](../examples/regroup.json), one, two and three leaves can produce `p`, `q` and `r` respectively. Four leaves can produce `p` by grouping the two pairs into `q` states and combining them. Replacing one leaf by such a four-leaf subtree adds three leaves and preserves its output. Every positive leaf count is covered, and every bracketing is AC equivalent. [missing-four.json](../examples/missing-four.json) removes the last rule. A split into one and three leaves cannot combine `p` and `r`. A split into two and two cannot combine `q` and `q`. The [four-leaf term](../examples/four.term.json) is therefore rejected.

## Output contract

Both verdicts exit successfully. Check the JSON field `universal`, which is a Boolean. The field `rounds` counts saturation passes, including a final stable pass when needed. It is unrelated to an upper bound on the number of leaves. A negative result includes `witness` and its exact `outputs`, possibly nonempty but disjoint from `final`. The witness is not guaranteed minimal. With `--term` the fields are `accepted` and `outputs` for that term alone. Invalid input exits with a nonzero status.

## Python API

```python
import json
from pathlib import Path
from solver import decide, outputs, parse

data = json.loads(Path("examples/without-relabel.json").read_text(encoding="utf-8"))
machine = parse(data)
result = decide(machine)
assert result["universal"] is False
assert outputs(machine, result["witness"]).isdisjoint(machine.final)
```
