import Checkmate.Check

namespace Checkmate

inductive Kind where
  | shape | args | size | unjoin | callJoin | notTail | notJoin | escape | jumpFn
  deriving DecidableEq, Repr, Inhabited

structure Fail where
  kind : Kind
  label : Nat
  path : List Nat
  deriving Repr, Inhabited

def Fail.under (i : Nat) (f : Fail) : Fail := { f with path := i :: f.path }

def fail (k : Kind) (l : Nat := 0) : Option Fail := some ⟨k, l, []⟩

mutual

def why : List Bool → List Bool → Nat → Expr → Expr → Option Fail
  | _, _, _, .ret a, .ret a' => if a == a' then none else fail .args
  | σ, tl, jl, .add a b e, .add a' b' e' =>
    if a == a' && b == b' then (why σ tl jl e e').map (·.under 0) else fail .args
  | σ, tl, jl, .lets as e, .lets as' e' =>
    if as == as' then (why σ tl jl e e').map (·.under 0) else fail .args
  | σ, tl, jl, .bind e₁ e₂, .bind e₁' e₂' =>
    ((why σ [] jl e₁ e₁').map (·.under 0)).or ((why σ tl jl e₂ e₂').map (·.under 1))
  | σ, tl, jl, .case a z s, .case a' z' s' =>
    if a == a' then ((why σ tl jl z z').map (·.under 0)).or ((why σ tl jl s s').map (·.under 1))
    else fail .args
  | σ, tl, jl, .group ds bs e, .group ds' bs' e' =>
    (whys (cvt ds ds' ++ σ) (cvt ds ds' ++ tl) (jl + bs.length) ds ds' bs bs' 0).or
      ((why (cvt ds ds' ++ σ) (cvt ds ds' ++ tl) (jl + bs.length) e e').map (·.under bs.length))
  | σ, _, _, .call f as, .call f' as' =>
    if f == f' && as == as' then (if σ[f]? != some true then none else fail .callJoin f)
    else fail .args
  | σ, tl, _, .call f as, .jump f' as' =>
    if f == f' && as == as' then
      (if tl[f]? == some true then none else if σ[f]? == some true then fail .notTail f
        else fail .notJoin f)
    else fail .args
  | σ, _, jl, .jump j as, .jump j' as' =>
    if j == j' && as == as' then
      (if j < jl then (if σ[j]? != some true then none else fail .jumpFn j) else fail .escape j)
    else fail .args
  | _, _, _, _, _ => fail .shape

def whys : List Bool → List Bool → Nat → List Sig → List Sig → List Expr → List Expr → Nat →
    Option Fail
  | _, _, _, [], [], [], [], _ => none
  | σ, tl, jl, d :: ds, d' :: ds', b :: bs, b' :: bs', i =>
    (if d.arity == d'.arity then
      (match d.join, d'.join with
        | false, false => why σ [] 0 b b'
        | false, true => why σ tl 0 b b'
        | true, true => why σ tl jl b b'
        | true, false => fail .unjoin).map (Fail.under i)
    else fail .args) |>.or (whys σ tl jl ds ds' bs bs' (i + 1))
  | _, _, _, _, _, _, _, _ => fail .size

end

theorem isNone_or (a b : Option Fail) : (a.or b).isNone = (a.isNone && b.isNone) := by
  cases a <;> rfl

theorem isNone_map (a : Option Fail) (f : Fail → Fail) : (a.map f).isNone = a.isNone := by
  cases a <;> rfl

theorem isNone_ite (c : Bool) (x : Option Fail) (y : Fail) :
    (if c = true then x else some y).isNone = (c && x.isNone) := by
  cases c <;> simp

mutual

theorem why_ok : ∀ (σ tl : List Bool) (jl : Nat) (e e' : Expr),
    (why σ tl jl e e').isNone = ok σ tl jl e e'
  | σ, tl, jl, e, e' => by
    cases e <;> cases e' <;>
      simp only [why, ok, isNone_or, isNone_map, fail, Option.isNone_some, why_ok, whys_ok]
    all_goals (repeat' split) <;> (try simp_all)
    all_goals first
      | exact why_ok _ _ _ _ _
      | rw [why_ok, why_ok]
      | exact fun h => absurd h (by omega)

theorem whys_ok : ∀ (σ tl : List Bool) (jl : Nat) (ds ds' : List Sig) (bs bs' : List Expr)
    (i : Nat), (whys σ tl jl ds ds' bs bs' i).isNone = oks σ tl jl ds ds' bs bs'
  | σ, tl, jl, ds, ds', [], bs', i => by
    cases ds <;> cases ds' <;> cases bs' <;> simp [whys, oks, fail]
  | σ, tl, jl, ds, ds', b :: bs, bs', i => by
    cases ds with
    | nil => cases ds' <;> cases bs' <;> simp [whys, oks, fail]
    | cons d ds =>
      cases ds' with
      | nil => cases bs' <;> simp [whys, oks, fail]
      | cons d' ds' =>
        cases bs' with
        | nil => simp [whys, oks, fail]
        | cons b' bs' =>
          simp only [whys, oks, isNone_or, whys_ok σ tl jl ds ds' bs bs' (i + 1)]
          cases hd : d.join <;> cases hd' : d'.join <;> by_cases ha : d.arity = d'.arity <;>
            simp [ha, fail, why_ok]

end

theorem why_check (e e' : Expr) : (why [] [] 0 e e').isNone = check e e' := why_ok [] [] 0 e e'

end Checkmate
