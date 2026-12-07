namespace Checkmate

inductive Atom where
  | lit (n : Nat)
  | var (i : Nat)
  deriving DecidableEq, Repr, Inhabited

structure Sig where
  join : Bool
  arity : Nat
  deriving DecidableEq, Repr, Inhabited

inductive Expr where
  | ret (a : Atom)
  | add (a b : Atom) (e : Expr)
  | lets (as : List Atom) (e : Expr)
  | bind (e₁ e₂ : Expr)
  | case (a : Atom) (z s : Expr)
  | group (ds : List Sig) (bs : List Expr) (e : Expr)
  | call (f : Nat) (as : List Atom)
  | jump (j : Nat) (as : List Atom)
  deriving Repr, Inhabited

inductive Lab where
  | fn (ρ : List Nat) (κ : List Lab) (ds : List Sig) (bs : List Expr) (i : Nat)
  | jn

inductive Out where
  | val (v : Nat)
  | jmp (j : Nat) (vs : List Nat) (k : Nat)
  | err
  deriving DecidableEq, Repr

def Atom.get (ρ : List Nat) : Atom → Option Nat
  | .lit n => some n
  | .var i => ρ[i]?

def gets (ρ : List Nat) (as : List Atom) : Option (List Nat) := as.mapM (·.get ρ)

def isJoin (ds : List Sig) (i : Nat) : Bool := (ds[i]?.map (·.join)).getD false

def arity (ds : List Sig) (i : Nat) : Nat := (ds[i]?.map (·.arity)).getD 0

def mk (ρ : List Nat) (κ : List Lab) (ds : List Sig) (bs : List Expr) : List Lab :=
  (List.range bs.length).map fun i => if isJoin ds i then .jn else .fn ρ κ ds bs i

def ap : Option Out → Option Out
  | some (.jmp ..) => some .err
  | r => r

def eval : Nat → List Nat → List Lab → Expr → Option Out
  | _, ρ, _, .ret a =>
    match a.get ρ with
    | some v => some (.val v)
    | none => some .err
  | n, ρ, κ, .add a b e =>
    match a.get ρ, b.get ρ with
    | some x, some y => eval n ((x + y) :: ρ) κ e
    | _, _ => some .err
  | n, ρ, κ, .lets as e =>
    match gets ρ as with
    | some vs => eval n (vs ++ ρ) κ e
    | none => some .err
  | n, ρ, κ, .bind e₁ e₂ =>
    match eval n ρ κ e₁ with
    | some (.val v) => eval n (v :: ρ) κ e₂
    | r => r
  | n, ρ, κ, .case a z s =>
    match a.get ρ with
    | some 0 => eval n ρ κ z
    | some (v+1) => eval n (v :: ρ) κ s
    | none => some .err
  | 0, ρ, κ, .group ds bs e =>
    match eval 0 ρ (mk ρ κ ds bs ++ κ) e with
    | some (.jmp j vs k) =>
      match bs[j]? with
      | none => some (.jmp (j - bs.length) vs k)
      | some _ => if isJoin ds j then none else some .err
    | r => r
  | m+1, ρ, κ, .group ds bs e =>
    match eval (m+1) ρ (mk ρ κ ds bs ++ κ) e with
    | some (.jmp j vs k) =>
      match bs[j]? with
      | none => some (.jmp (j - bs.length) vs k)
      | some b =>
        if isJoin ds j then
          if vs.length = arity ds j then eval (min k m) ρ κ (.group ds bs (.lets (vs.map .lit) b))
          else some .err
        else some .err
    | r => r
  | 0, ρ, κ, .call f as =>
    match gets ρ as, κ[f]? with
    | some _, some (.fn ..) => none
    | _, _ => some .err
  | m+1, ρ, κ, .call f as =>
    match gets ρ as, κ[f]? with
    | some vs, some (.fn ρ' κ' ds bs i) =>
      match bs[i]? with
      | some b =>
        if vs.length = arity ds i then ap (eval m (vs ++ ρ') (mk ρ' κ' ds bs ++ κ') b)
        else some .err
      | none => some .err
    | _, _ => some .err
  | 0, ρ, _, .jump _ as =>
    match gets ρ as with
    | some _ => none
    | none => some .err
  | m+1, ρ, _, .jump j as =>
    match gets ρ as with
    | some vs => some (.jmp j vs m)
    | none => some .err
termination_by n _ _ e => (n, sizeOf e)

def run (n : Nat) (e : Expr) : Option Out := ap (eval n [] [] e)

end Checkmate
