import Checkmate

open Checkmate

abbrev G := StateM (Nat × Nat)

def next : G Nat := modifyGet fun (s, c) =>
  let s := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
  (s / 65536, (s, c))

def pick (n : Nat) : G Nat := return (← next) % max n 1

def fresh (p : String) : G String := modifyGet fun (s, c) => (s!"{p}{c}", (s, c + 1))

structure Env where
  vs : List String := []
  ls : List (String × Nat × Bool) := []
  jl : List String := []

def visible (ls : List (String × Nat × Bool)) : List (String × Nat × Bool) :=
  ls.foldl (fun acc l => if acc.any (·.1 == l.1) then acc else acc ++ [l]) []

def atom (env : Env) : G Arg := do
  if env.vs.isEmpty || (← pick 4) == 0 then return .num (← pick 6)
  return .name (env.vs[← pick env.vs.length]!)

def atoms (env : Env) (k : Nat) : G (List Arg) := (List.range k).mapM fun _ => atom env

def callable (env : Env) (join : Bool) : List (String × Nat × Bool) :=
  (visible env.ls).filter fun l => l.2.2 == join && (!join || env.jl.contains l.1)

def leaf (env : Env) : G Syn := do
  let fs := callable env false
  let js := callable env true
  match ← pick 4 with
  | 0 => if fs.isEmpty then .ret <$> atom env else
      let (f, k, _) := fs[← pick fs.length]!
      return .call f (← atoms env k)
  | 1 =>
      let vis := visible env.ls
      if !vis.isEmpty && (← pick 16) == 0 then
        let (j, k, _) := vis[← pick vis.length]!
        return .jump j (← atoms env k)
      if js.isEmpty then .ret <$> atom env else
      let (j, k, _) := js[← pick js.length]!
      return .jump j (← atoms env k)
  | _ => .ret <$> atom env

def label (env : Env) : G String := do
  let vis := visible env.ls
  if !vis.isEmpty && (← pick 8) == 0 then return vis[← pick vis.length]!.1
  fresh "f"

partial def gen (d : Nat) (env : Env) : G Syn := do
  if d == 0 then return ← leaf env
  match ← pick 13 with
  | 0 => leaf env
  | 1 => do
    let x ← fresh "x"
    return .add x (← atom env) (← atom env) (← gen (d - 1) { env with vs := x :: env.vs })
  | 2 => do
    let x ← fresh "x"
    let e₁ ← if (← pick 2) == 0 then leaf env else gen (d - 1) env
    return .bind x e₁ (← gen (d - 1) { env with vs := x :: env.vs })
  | 3 => do
    let x ← fresh "x"
    return .case (← atom env) (← gen (d - 1) env) x (← gen (d - 1) { env with vs := x :: env.vs })
  | 4 | 5 | 6 | 7 => do
    let heads ← (List.range ((← pick 3) + 1)).mapM fun _ => do
      let k := (← pick 4) == 0
      let f ← label env
      let xs ← (List.range (← pick 3)).mapM fun _ => fresh "x"
      return (k, f, xs)
    let ls := heads.map (fun (k, f, xs) => (f, xs.length, k)) ++ env.ls
    let jl := heads.map (·.2.1) ++ env.jl
    let ds ← heads.mapM fun (k, f, xs) => do
      let inner : Env := if k then { vs := xs ++ env.vs, ls := ls, jl := jl }
        else { vs := xs ++ env.vs, ls := ls, jl := [] }
      return (k, f, xs, ← gen (d - 1) inner)
    return .group ds (← gen (d - 1) { env with ls := ls, jl := jl })
  | 8 | 9 => do
    let f ← fresh "f"
    let xs ← (List.range (← pick 3)).mapM fun _ => fresh "x"
    let fl := (f, xs.length, false)
    let fb ← gen (d - 1) { vs := xs ++ env.vs, ls := fl :: env.ls, jl := [] }
    let heads ← (List.range ((← pick 3) + 1)).mapM fun _ => do
      let g ← fresh "f"
      return (g, ← (List.range (← pick 3)).mapM fun _ => fresh "x")
    let q ← pick heads.length
    let gl := heads.map fun (g, ys) => (g, ys.length, false)
    let ds ← (List.range heads.length).mapM fun i => do
      let (g, ys) := heads[i]!
      let ls := if i == q then gl ++ fl :: env.ls else gl ++ env.ls
      return (false, g, ys, ← gen (d - 1) { vs := ys ++ env.vs, ls := ls, jl := [] })
    return .group [(false, f, xs, fb)] (.group ds (← gen (d - 1) { env with ls := gl ++ env.ls }))
  | _ => leaf env

partial def count : Syn → Nat
  | .ret _ | .call .. | .jump .. => 0
  | .add _ _ _ e => count e
  | .bind _ e₁ e₂ => count e₁ + count e₂
  | .case _ z _ s => count z + count s
  | .group ds e =>
    (ds.map fun (k, _, _, b) => (if k then 0 else 1) + count b).sum + count e

partial def mutate (k : Nat) : Syn → StateM Nat Syn
  | .ret a => pure (.ret a)
  | .add x a b e => return .add x a b (← mutate k e)
  | .bind x e₁ e₂ => return .bind x (← mutate k e₁) (← mutate k e₂)
  | .case a z x s => return .case a (← mutate k z) x (← mutate k s)
  | .group ds e => do
    let mut fs := []
    let mut ds' := []
    for (j, f, xs, b) in ds do
      let i ← if j then pure (k + 1) else modifyGet fun i => (i, i + 1)
      if i == k then fs := f :: fs
      ds' := ds' ++ [(j || i == k, f, xs, ← mutate k b)]
    let e ← mutate k e
    return .group (ds'.map fun (j, f, xs, b) => (j, f, xs, jumps fs b)) (jumps fs e)
  | .call f as => pure (.call f as)
  | .jump j as => pure (.jump j as)

def fuel : Nat := 200

def main (args : List String) : IO UInt32 := do
  let n := (args[0]? >>= String.toNat?).getD 10000
  let seed := (args[1]? >>= String.toNat?).getD 1
  let depth := (args[2]? >>= String.toNat?).getD 5
  let mut st := (seed, 0)
  let mut ident := 0
  let mut groups := 0
  let mut joined := 0
  let mut refused := 0
  let mut mutants := 0
  let mut kept := 0
  let mut caught := 0
  let mut bad := 0
  let mut unmoved := 0
  let mut extra := 0
  let mut relocs := 0
  for _ in [0:n] do
    let (s, st') := (gen depth {}).run st
    st := st'
    let some e := (lower [] [] s).toOption | do
      IO.println s!"lowering failed:\n{s.show 0}"; bad := bad + 1; continue
    groups := groups + count s
    if !check e e then continue
    ident := ident + 1
    let mut ms := s
    let mut em := e
    let mut fine := true
    for x in sinks s do
      let some ex := (lower [] [] x).toOption | do
        IO.println s!"relocated program does not lower:\n{x.show 0}"; bad := bad + 1; fine := false; break
      if !move em ex then
        unmoved := unmoved + 1
        IO.println s!"relocation rejected:\n{ms.show 0}"
        fine := false
        break
      relocs := relocs + 1
      ms := x
      em := ex
    if !fine then continue
    let t := contify ms
    let some e' := (lower [] [] t).toOption | do
      IO.println s!"contified program does not lower:\n{t.show 0}"; bad := bad + 1; continue
    if check em e' then
      joined := joined + (count s - count t)
      extra := extra + (count (contify s) - count t)
      if run fuel e != run fuel e' then
        IO.println s!"accepted but behaviour differs:\n{s.show 0}"; bad := bad + 1
    else
      refused := refused + 1
      if refused ≤ 3 then
        IO.println s!"pass output rejected ({((why [] [] 0 em e').map (blame ms)).getD "?"}):\n{s.show 0}"
    if count s > 0 then
      let (k, st') := (pick (count s)).run st
      st := st'
      let m := ((mutate k s).run' 0).run
      let some eu := (lower [] [] m).toOption | continue
      mutants := mutants + 1
      let differs := run fuel e != run fuel eu
      if check e eu then
        kept := kept + 1
        if differs then
          IO.println s!"accepted mutant differs:\n{s.show 0}"; bad := bad + 1
      else if differs then caught := caught + 1
      match why [] [] 0 e eu with
      | some f =>
        if (blame s f).contains '#' then
          IO.println s!"unnamed blame {repr f}:\n{s.show 0}"; bad := bad + 1
      | none => pure ()
  IO.println s!"programs: {n}, accepted unchanged: {ident}, functions: {groups}"
  IO.println s!"pass: {joined} functions contified, {extra} only after {relocs} relocation rounds, {unmoved + refused} outputs rejected"
  IO.println s!"mutants: {mutants}, accepted: {kept}, rejected with changed behaviour: {caught}"
  IO.println s!"failures: {bad}"
  pure (if bad == 0 && refused == 0 && unmoved == 0 then 0 else 1)
