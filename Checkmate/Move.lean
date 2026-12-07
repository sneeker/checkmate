import Checkmate.Machine

namespace Checkmate

def Atom.ren (vr : Nat → Nat) : Atom → Atom
  | .lit n => .lit n
  | .var i => .var (vr i)

def up (vr : Nat → Nat) (a : Nat) (i : Nat) : Nat := if i < a then i else vr (i - a) + a

def lup (lr : Nat → Option Nat) (k : Nat) (j : Nat) : Option Nat :=
  if j < k then some j else (lr (j - k)).map (· + k)

def ldrop (lr : Nat → Option Nat) (k : Nat) (j : Nat) : Option Nat :=
  if j < k then some j else if j = k then none else (lr (j - k - 1)).map (· + k)

def lsink (lr : Nat → Option Nat) (k : Nat) (j : Nat) : Option Nat :=
  if j < k then some (j + 1) else if j = k then some 0 else (lr (j - k - 1)).map (· + k + 1)

def lfun (lr : Nat → Option Nat) (k : Nat) (j : Nat) : Option Nat :=
  if j = 0 then some 0 else (lr (j - 1)).map (· + k + 1)

def vfun (vr : Nat → Nat) (a b : Nat) : Nat → Nat := up (fun i => vr i + b) a

mutual

def mv : (Nat → Nat) → (Nat → Option Nat) → Expr → Expr → Bool
  | vr, _, .ret a, .ret a' => a.ren vr == a'
  | vr, lr, .add a b e, .add a' b' e' => a.ren vr == a' && b.ren vr == b' && mv (up vr 1) lr e e'
  | vr, lr, .lets as e, .lets as' e' =>
    as.map (·.ren vr) == as' && mv (up vr as.length) lr e e'
  | vr, lr, .bind e₁ e₂, .bind e₁' e₂' => mv vr lr e₁ e₁' && mv (up vr 1) lr e₂ e₂'
  | vr, lr, .case a z s, .case a' z' s' =>
    a.ren vr == a' && mv vr lr z z' && mv (up vr 1) lr s s'
  | vr, lr, .group ds bs e, .group ds' bs' e' =>
    (ds == ds' && mvs vr (lup lr bs.length) ds bs bs' && mv vr (lup lr bs.length) e e') ||
    (match ds, bs, e with
      | [df], [fb], .group gs gbs ge =>
        !df.join && gs == ds' && gs.all (!·.join) &&
          (match mvq vr (ldrop lr gbs.length) (lsink lr gbs.length) df gs gbs bs' 0 with
            | some (some (q, fb')) =>
              mv (vfun vr df.arity (arity gs q)) (lfun lr gbs.length) fb fb' &&
                mv vr (ldrop lr gbs.length) ge e'
            | _ => false)
      | _, _, _ => false)
  | vr, lr, .call f as, .call f' as' => lr f == some f' && as.map (·.ren vr) == as'
  | vr, lr, .jump j as, .jump j' as' => lr j == some j' && as.map (·.ren vr) == as'
  | _, _, _, _ => false

def mvs : (Nat → Nat) → (Nat → Option Nat) → List Sig → List Expr → List Expr → Bool
  | vr, lr, d :: ds, b :: bs, b' :: bs' => mv (up vr d.arity) lr b b' && mvs vr lr ds bs bs'
  | _, _, [], [], [] => true
  | _, _, _, _, _ => false

def mvq : (Nat → Nat) → (Nat → Option Nat) → (Nat → Option Nat) → Sig → List Sig → List Expr →
    List Expr → Nat → Option (Option (Nat × Expr))
  | vr, le, lg, df, d :: ds, b :: bs, b' :: bs', i =>
    let rest := mvq vr le lg df ds bs bs' (i + 1)
    let wrapped := match b' with
      | .group [df'] [fb'] gb' => if df' == df && mv (up vr d.arity) lg b gb' then some fb' else none
      | _ => none
    match wrapped, rest with
    | some fb', some none => some (some (i, fb'))
    | _, _ => if mv (up vr d.arity) le b b' then rest else none
  | _, _, _, _, [], [], [], _ => some none
  | _, _, _, _, _, _, _, _ => none

end

def move (e e' : Expr) : Bool := mv id some e e'

end Checkmate
