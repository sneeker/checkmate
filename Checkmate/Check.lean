import Checkmate.Ir

namespace Checkmate

def cvt (ds ds' : List Sig) : List Bool := List.zipWith (fun d d' => !d.join && d'.join) ds ds'

mutual

def ok : List Bool → List Bool → Nat → Expr → Expr → Bool
  | _, _, _, .ret a, .ret a' => a == a'
  | σ, tl, jl, .add a b e, .add a' b' e' => a == a' && b == b' && ok σ tl jl e e'
  | σ, tl, jl, .lets as e, .lets as' e' => as == as' && ok σ tl jl e e'
  | σ, tl, jl, .bind e₁ e₂, .bind e₁' e₂' => ok σ [] jl e₁ e₁' && ok σ tl jl e₂ e₂'
  | σ, tl, jl, .case a z s, .case a' z' s' => a == a' && ok σ tl jl z z' && ok σ tl jl s s'
  | σ, tl, jl, .group ds bs e, .group ds' bs' e' =>
    oks (cvt ds ds' ++ σ) (cvt ds ds' ++ tl) (jl + bs.length) ds ds' bs bs' &&
      ok (cvt ds ds' ++ σ) (cvt ds ds' ++ tl) (jl + bs.length) e e'
  | σ, _, _, .call f as, .call f' as' => f == f' && as == as' && σ[f]? != some true
  | _, tl, _, .call f as, .jump f' as' => f == f' && as == as' && tl[f]? == some true
  | σ, _, jl, .jump j as, .jump j' as' =>
    j == j' && as == as' && decide (j < jl) && σ[j]? != some true
  | _, _, _, _, _ => false

def oks : List Bool → List Bool → Nat → List Sig → List Sig → List Expr → List Expr → Bool
  | _, _, _, [], [], [], [] => true
  | σ, tl, jl, d :: ds, d' :: ds', b :: bs, b' :: bs' =>
    d.arity == d'.arity &&
      (match d.join, d'.join with
        | false, false => ok σ [] 0 b b'
        | false, true => ok σ tl 0 b b'
        | true, true => ok σ tl jl b b'
        | true, false => false) &&
      oks σ tl jl ds ds' bs bs'
  | _, _, _, _, _, _, _ => false

end

def check (e e' : Expr) : Bool := ok [] [] 0 e e'

end Checkmate
