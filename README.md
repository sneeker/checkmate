# checkmate

Translation validation for contification in Lean 4. An untrusted pass turns
local functions into join points in the style of Kennedy's "Compiling with
Continuations, Continued" (ICFP 2007) and a checker proved sound in Lean
accepts or rejects each result

`loop` is sunk into its only caller and becomes a join point, then a forged
target is rejected:

<p align="center"><img src="assets/contify.gif" alt="" width="860"></p>

```sh
lake exe checkmate examples/move.cm
lake exe checkmate examples/escape.cm examples/forged.cm
```

When `check` accepts source and target agree at every fuel so they return
the same value, fail in the same way or both diverge:

```lean
theorem check_sound {e e' : Expr} (h : check e e' = true) (n : Nat) :
    run n e = run n e'
```

Functions take any number of arguments and bind in mutually recursive groups.
Any subset of a group can become join points while the rest stay functions,
following Fluet and Weeks' "Contification Using Dominators" (ICFP 2001)

## Example

The same two runs in a terminal, then the fuzzer over the whole pipeline
with 5000 random programs:

<img src="assets/demo.gif" alt="" width="830">

## Relocation

Fluet and Weeks also move a function into the body of its only caller so
that a call which is in tail position there becomes a jump. A second checker
 accepts a target in which a function has been sunk into a sibling
member renaming de Bruijn values and labels as the scopes change and its
proof composes with `check_sound`:

```lean
theorem pipe_sound {e e₁ e₂ : Expr} (h₁ : move e e₁ = true) (h₂ : check e₁ e₂ = true)
    (n : Nat) : run n e = run n e₂
```