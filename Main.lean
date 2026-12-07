import Checkmate

open Checkmate

def fuel : Nat := 1000000

def gas : Nat := 1000000000

def result : Option (Option Out) → String
  | some (some (.val v)) => toString v
  | some (some .err) => "error"
  | some (some (.jmp ..)) => "error"
  | some none => "out of fuel"
  | none => "out of gas"

def exe (e : Expr) : Option (Option Out) := exec gas (start fuel e).1 (start fuel e).2

def load (path : String) : IO Syn := do
  match parse (← IO.FS.readFile path) with
  | .ok s => pure s
  | .error m => throw (IO.userError s!"{path}: {m}")

def core (s : Syn) : IO Expr :=
  match lower [] [] s with
  | .ok e => pure e
  | .error m => throw (IO.userError m)

def verdict (s t : Syn) : IO UInt32 := do
  let e ← core s
  let e' ← core t
  let ok := check e e'
  if ok then IO.println "check: accepted"
  else IO.println s!"check: rejected, {((why [] [] 0 e e').map (blame s)).getD "no reason found"}"
  IO.println s!"source: {result (exe e)}"
  IO.println s!"target: {result (exe e')}"
  pure (if ok then 0 else 1)

def cli : List String → IO UInt32
  | [src] => do
    let s ← load src
    let ms := sinks s
    let m := ms.getLastD s
    let t := contify m
    IO.println (t.show 0)
    let mut moved := true
    let mut prev ← core s
    for x in ms do
      let e ← core x
      moved := moved && move prev e
      prev := e
    if !ms.isEmpty then
      IO.println s!"move: {if moved then "accepted" else "rejected"}, {ms.length} round(s)"
    let r ← verdict m t
    pure (if moved then r else 1)
  | [src, tgt] => do verdict (← load src) (← load tgt)
  | _ => do
    IO.eprintln "usage: checkmate SOURCE [TARGET]"
    pure 2

def main (args : List String) : IO UInt32 := do
  try cli args catch e => do
    IO.eprintln s!"checkmate: {e}"
    pure 2
