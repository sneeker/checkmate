import Checkmate.Ir

namespace Checkmate

inductive Sx where
  | atom (s : String)
  | list (xs : List Sx)
  deriving Inhabited

def tokens (s : String) : List String :=
  let s := "\n".intercalate (s.splitOn "\n" |>.map (fun l => (l.splitOn ";").headD ""))
  let s := s.replace "(" " ( " |>.replace ")" " ) "
  s.split Char.isWhitespace |>.filter (· ≠ "")

partial def sx : List String → Except String (Sx × List String)
  | "(" :: rest =>
    let rec go (acc : Array Sx) : List String → Except String (Sx × List String)
      | ")" :: rest => pure (.list acc.toList, rest)
      | [] => throw "unclosed ("
      | ts => do
        let (x, rest) ← sx ts
        go (acc.push x) rest
    go #[] rest
  | ")" :: _ => throw "unexpected )"
  | t :: rest => pure (.atom t, rest)
  | [] => throw "unexpected end of input"

inductive Arg where
  | num (n : Nat)
  | name (x : String)
  deriving BEq, Inhabited, Repr

inductive Syn where
  | ret (a : Arg)
  | add (x : String) (a b : Arg) (e : Syn)
  | bind (x : String) (e₁ e₂ : Syn)
  | case (a : Arg) (z : Syn) (x : String) (s : Syn)
  | group (ds : List (Bool × String × List String × Syn)) (e : Syn)
  | call (f : String) (as : List Arg)
  | jump (j : String) (as : List Arg)
  deriving Inhabited

abbrev Def := Bool × String × List String × Syn

def arg : Sx → Except String Arg
  | .atom s => pure (match s.toNat? with | some n => .num n | none => .name s)
  | .list _ => throw "expected an atom"

def name : Sx → Except String String
  | .atom s => if s.toNat?.isSome then throw s!"expected a name, got {s}" else pure s
  | .list _ => throw "expected a name"

def head : Sx → Except String (String × List String)
  | .list (f :: xs) => do pure (← name f, ← xs.mapM name)
  | _ => throw "expected (name params...)"

partial def syn : Sx → Except String Syn
  | .atom s => .ret <$> arg (.atom s)
  | .list [.atom "let", x, .list [.atom "+", a, b], e] => do
    pure (.add (← name x) (← arg a) (← arg b) (← syn e))
  | .list [.atom "let", x, e₁, e₂] => do pure (.bind (← name x) (← syn e₁) (← syn e₂))
  | .list [.atom "case", a, z, .list [x, s]] => do
    pure (.case (← arg a) (← syn z) (← name x) (← syn s))
  | .list [.atom "fun", h, b, e] => do
    let (f, xs) ← head h
    pure (.group [(false, f, xs, ← syn b)] (← syn e))
  | .list [.atom "join", h, b, e] => do
    let (j, xs) ← head h
    pure (.group [(true, j, xs, ← syn b)] (← syn e))
  | .list [.atom "letrec", .list ds, e] => do pure (.group (← ds.mapM (defn false)) (← syn e))
  | .list [.atom "joinrec", .list ds, e] => do pure (.group (← ds.mapM (defn true)) (← syn e))
  | .list (.atom "jump" :: j :: as) => do pure (.jump (← name j) (← as.mapM arg))
  | .list (f :: as) => do pure (.call (← name f) (← as.mapM arg))
  | _ => throw "malformed expression"
where
  defn (k : Bool) : Sx → Except String Def
    | .list [.atom "join", h, b] => do
      let (f, xs) ← head h
      pure (true, f, xs, ← syn b)
    | .list [h, b] => do
      let (f, xs) ← head h
      pure (k, f, xs, ← syn b)
    | _ => throw "expected ((name params...) body)"

def parse (s : String) : Except String Syn := do
  match ← sx (tokens s) with
  | (x, []) => syn x
  | (_, t :: _) => throw s!"trailing input at {t}"

def lowerArg (vs : List String) : Arg → Except String Atom
  | .num n => pure (.lit n)
  | .name x => match vs.idxOf? x with
    | some i => pure (.var i)
    | none => throw s!"unbound variable {x}"

def label (ls : List (String × Nat)) (f : String) (n : Nat) : Except String Nat :=
  match ls.findIdx? (·.1 == f) with
  | some i =>
    let k := (ls[i]?.map (·.2)).getD 0
    if k == n then pure i else throw s!"{f} takes {k} arguments, given {n}"
  | none => throw s!"unbound label {f}"

partial def lower (vs : List String) (ls : List (String × Nat)) : Syn → Except String Expr
  | .ret a => .ret <$> lowerArg vs a
  | .add x a b e => do pure (.add (← lowerArg vs a) (← lowerArg vs b) (← lower (x :: vs) ls e))
  | .bind x e₁ e₂ => do pure (.bind (← lower vs ls e₁) (← lower (x :: vs) ls e₂))
  | .case a z x s => do pure (.case (← lowerArg vs a) (← lower vs ls z) (← lower (x :: vs) ls s))
  | .group ds e => do
    let ls := ds.map (fun (_, f, xs, _) => (f, xs.length)) ++ ls
    let sigs := ds.map (fun (k, _, xs, _) => ({ join := k, arity := xs.length } : Sig))
    let bs ← ds.mapM (fun (_, _, xs, b) => lower (xs ++ vs) ls b)
    pure (.group sigs bs (← lower vs ls e))
  | .call f as => do pure (.call (← label ls f as.length) (← as.mapM (lowerArg vs)))
  | .jump j as => do pure (.jump (← label ls j as.length) (← as.mapM (lowerArg vs)))

def Arg.show : Arg → String
  | .num n => toString n
  | .name x => x

def pad (n : Nat) : String := "".pushn ' ' n

def spaced (xs : List String) : String := " ".intercalate xs

partial def Syn.show (d : Nat) : Syn → String
  | .ret a => a.show
  | .add x a b e => s!"(let {x} (+ {a.show} {b.show})\n{pad (d+2)}{e.show (d+2)})"
  | .bind x e₁ e₂ => s!"(let {x} {e₁.show (d+2)}\n{pad (d+2)}{e₂.show (d+2)})"
  | .case a z x s =>
    s!"(case {a.show}\n{pad (d+2)}{z.show (d+2)}\n{pad (d+2)}({x} {s.show (d+4)}))"
  | .group [(k, f, xs, b)] e => one (if k then "join" else "fun") f xs b e
  | .group ds e =>
    if ds.all (·.1) then group "joinrec" ds e else group "letrec" ds e
  | .call f as => s!"({spaced (f :: as.map Arg.show)})"
  | .jump j as => s!"({spaced ("jump" :: j :: as.map Arg.show)})"
where
  one (kw f : String) (xs : List String) (b e : Syn) : String :=
    s!"({kw} ({spaced (f :: xs)})\n{pad (d+2)}{b.show (d+2)}\n{pad (d+2)}{e.show (d+2)})"
  group (kw : String) (ds : List Def) (e : Syn) : String :=
    let c := d + kw.length + 3
    let all := ds.all (·.1)
    let defs := ds.map fun (k, f, xs, b) =>
      if k && !all then s!"(join ({spaced (f :: xs)})\n{pad (c+1)}{b.show (c+1)})"
      else s!"(({spaced (f :: xs)})\n{pad (c+1)}{b.show (c+1)})"
    s!"({kw} ({s!"\n{pad c}".intercalate defs})\n{pad (d+2)}{e.show (d+2)})"

end Checkmate
