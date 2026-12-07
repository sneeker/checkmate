import Checkmate.Surface

namespace Checkmate

def bound (f : String) (ds : List Def) : Bool := ds.any (·.2.1 == f)

partial def tail (f : String) (t : Bool) : Syn → Bool
  | .ret _ => true
  | .add _ _ _ e => tail f t e
  | .bind _ e₁ e₂ => tail f false e₁ && tail f t e₂
  | .case _ z _ s => tail f t z && tail f t s
  | .group ds e => bound f ds || (ds.all (fun (k, _, _, b) => tail f (k && t) b) && tail f t e)
  | .call g _ => g != f || t
  | .jump g _ => g != f

partial def closed (ls : List String) : Syn → Bool
  | .ret _ => true
  | .add _ _ _ e => closed ls e
  | .bind _ e₁ e₂ => closed ls e₁ && closed ls e₂
  | .case _ z _ s => closed ls z && closed ls s
  | .group ds e =>
    let ls := ds.map (·.2.1) ++ ls
    ds.all (fun (k, _, _, b) => !k || closed ls b) && closed ls e
  | .call _ _ => true
  | .jump g _ => ls.contains g

partial def jumps (fs : List String) : Syn → Syn
  | .ret a => .ret a
  | .add x a b e => .add x a b (jumps fs e)
  | .bind x e₁ e₂ => .bind x (jumps fs e₁) (jumps fs e₂)
  | .case a z x s => .case a (jumps fs z) x (jumps fs s)
  | .group ds e =>
    let fs := fs.filter (!bound · ds)
    .group (ds.map (fun (k, f, xs, b) => (k, f, xs, jumps fs b))) (jumps fs e)
  | .call g as => if fs.contains g then .jump g as else .call g as
  | .jump g as => .jump g as

partial def keep (ds : List Def) (e : Syn) (fs : List String) : List String :=
  let fs' := fs.filter fun f =>
    tail f true e &&
      ds.all (fun (k, g, _, b) => tail f (k || fs.contains g) b) &&
      ds.all (fun (_, g, _, b) => g != f || closed [] b)
  if fs'.length == fs.length then fs else keep ds e fs'

partial def contify : Syn → Syn
  | .ret a => .ret a
  | .add x a b e => .add x a b (contify e)
  | .bind x e₁ e₂ => .bind x (contify e₁) (contify e₂)
  | .case a z x s => .case a (contify z) x (contify s)
  | .group ds e =>
    let ds := ds.map (fun (k, f, xs, b) => (k, f, xs, contify b))
    let e := contify e
    let fs := keep ds e (ds.filterMap fun (k, f, _, _) => if k then none else some f)
    .group (ds.map fun (k, f, xs, b) => (k || fs.contains f, f, xs, jumps fs b)) (jumps fs e)
  | .call f as => .call f as
  | .jump j as => .jump j as

partial def refs : Syn → List String
  | .ret _ => []
  | .add _ _ _ e => refs e
  | .bind _ e₁ e₂ => refs e₁ ++ refs e₂
  | .case _ z _ s => refs z ++ refs s
  | .group ds e => ds.flatMap (refs ·.2.2.2) ++ refs e
  | .call f _ => [f]
  | .jump j _ => [j]

def Arg.names : Arg → List String
  | .num _ => []
  | .name x => [x]

partial def names : Syn → List String
  | .ret a => a.names
  | .add x a b e => x :: a.names ++ b.names ++ names e
  | .bind x e₁ e₂ => x :: names e₁ ++ names e₂
  | .case a z x s => x :: a.names ++ names z ++ names s
  | .group ds e => ds.flatMap (fun (_, _, xs, b) => xs ++ names b) ++ names e
  | .call _ as | .jump _ as => as.flatMap Arg.names

def relocate (f : String) (xs : List String) (fb : Syn) (gs : List Def) (ge : Syn) : Option Syn :=
  if gs.any (·.1) || bound f gs || (refs ge).contains f then none else
  match (List.range gs.length).filter (fun i => ((gs[i]?.map (refs ·.2.2.2)).getD []).contains f) with
  | [q] => do
    let (k, g, ys, gb) ← gs[q]?
    let free := (names fb).filter (!xs.contains ·)
    if ys.any free.contains || (refs fb).any (fun r => r != f && bound r gs) then none
    else some (.group (gs.set q (k, g, ys, .group [(false, f, xs, fb)] gb)) ge)
  | _ => none

partial def sinkN : Syn → Syn × Nat × Bool
  | .ret a => (.ret a, 0, false)
  | .add x a b e => let (e, n, _) := sinkN e; (.add x a b e, n, false)
  | .bind x e₁ e₂ =>
    let (e₁, n₁, _) := sinkN e₁
    let (e₂, n₂, _) := sinkN e₂
    (.bind x e₁ e₂, n₁ + n₂, false)
  | .case a z x s =>
    let (z, n₁, _) := sinkN z
    let (s, n₂, _) := sinkN s
    (.case a z x s, n₁ + n₂, false)
  | .group ds e =>
    let rs := ds.map fun (k, f, xs, b) => let (b, n, _) := sinkN b; ((k, f, xs, b), n)
    let ds := rs.map (·.1)
    let (e, m, top) := sinkN e
    let n := (rs.map (·.2)).sum + m
    match ds, e, top with
    | [(false, f, xs, fb)], .group gs ge, false =>
      match relocate f xs fb gs ge with
      | some r => (r, n + 1, true)
      | none => (.group ds e, n, false)
    | ds, e, _ => (.group ds e, n, false)
  | .call f as => (.call f as, 0, false)
  | .jump j as => (.jump j as, 0, false)

def sink (s : Syn) : Syn := (sinkN s).1

def sinks (s : Syn) : List Syn :=
  let rec go : Nat → Syn → List Syn
    | 0, _ => []
    | k + 1, s => let (t, n, _) := sinkN s; if n == 0 then [] else t :: go k t
  go 64 s

end Checkmate
