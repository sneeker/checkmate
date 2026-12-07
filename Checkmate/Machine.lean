import Checkmate.Ir

namespace Checkmate

inductive Frame where
  | bind (n : Nat) (ρ : List Nat) (κ : List Lab) (e : Expr)
  | ret
  | grp (n : Nat) (ρ : List Nat) (κ : List Lab) (ds : List Sig) (bs : List Expr)

inductive Mode where
  | ev (n : Nat) (ρ : List Nat) (κ : List Lab) (e : Expr)
  | ap (o : Option Out)

inductive Next where
  | done (o : Option Out)
  | go (n : Nat) (ρ : List Nat) (κ : List Lab) (e : Expr)

def handle (n : Nat) (ρ : List Nat) (κ : List Lab) (ds : List Sig) (bs : List Expr) :
    Option Out → Next
  | some (.jmp j vs k) =>
    match bs[j]? with
    | none => .done (some (.jmp (j - bs.length) vs k))
    | some b =>
      if isJoin ds j then
        match n with
        | 0 => .done none
        | m+1 =>
          if vs.length = arity ds j then .go (min k m) ρ κ (.group ds bs (.lets (vs.map .lit) b))
          else .done (some .err)
      else .done (some .err)
  | r => .done r

def fin : Next → Option Out
  | .done o => o
  | .go n ρ κ e => eval n ρ κ e

def step : Mode → List Frame → Mode × List Frame
  | .ev _ ρ _ (.ret a), s =>
    (.ap (match a.get ρ with | some v => some (.val v) | none => some .err), s)
  | .ev n ρ κ (.add a b e), s =>
    match a.get ρ, b.get ρ with
    | some x, some y => (.ev n ((x + y) :: ρ) κ e, s)
    | _, _ => (.ap (some .err), s)
  | .ev n ρ κ (.lets as e), s =>
    match gets ρ as with
    | some vs => (.ev n (vs ++ ρ) κ e, s)
    | none => (.ap (some .err), s)
  | .ev n ρ κ (.bind e₁ e₂), s => (.ev n ρ κ e₁, .bind n ρ κ e₂ :: s)
  | .ev n ρ κ (.case a z c), s =>
    match a.get ρ with
    | some 0 => (.ev n ρ κ z, s)
    | some (v+1) => (.ev n (v :: ρ) κ c, s)
    | none => (.ap (some .err), s)
  | .ev n ρ κ (.group ds bs e), s => (.ev n ρ (mk ρ κ ds bs ++ κ) e, .grp n ρ κ ds bs :: s)
  | .ev 0 ρ κ (.call f as), s =>
    (.ap (match gets ρ as, κ[f]? with
      | some _, some (.fn ..) => none
      | _, _ => some .err), s)
  | .ev (m+1) ρ κ (.call f as), s =>
    match gets ρ as, κ[f]? with
    | some vs, some (.fn ρ' κ' ds bs i) =>
      match bs[i]? with
      | some b =>
        if vs.length = arity ds i then (.ev m (vs ++ ρ') (mk ρ' κ' ds bs ++ κ') b, .ret :: s)
        else (.ap (some .err), s)
      | none => (.ap (some .err), s)
    | _, _ => (.ap (some .err), s)
  | .ev 0 ρ _ (.jump _ as), s =>
    (.ap (match gets ρ as with | some _ => none | none => some .err), s)
  | .ev (m+1) ρ _ (.jump j as), s =>
    (.ap (match gets ρ as with | some vs => some (.jmp j vs m) | none => some .err), s)
  | .ap o, .bind n ρ κ e :: s =>
    match o with
    | some (.val v) => (.ev n (v :: ρ) κ e, s)
    | r => (.ap r, s)
  | .ap o, .ret :: s => (.ap (ap o), s)
  | .ap o, .grp n ρ κ ds bs :: s =>
    match handle n ρ κ ds bs o with
    | .done o => (.ap o, s)
    | .go n ρ κ e => (.ev n ρ κ e, s)
  | .ap o, [] => (.ap o, [])

def exec : Nat → Mode → List Frame → Option (Option Out)
  | 0, _, _ => none
  | _ + 1, .ap o, [] => some o
  | g + 1, m, s =>
    let (m, s) := step m s
    exec g m s

def resume : List Frame → Option Out → Option Out
  | [], o => o
  | .bind n ρ κ e :: s, o =>
    resume s (match o with | some (.val v) => eval n (v :: ρ) κ e | r => r)
  | .ret :: s, o => resume s (ap o)
  | .grp n ρ κ ds bs :: s, o => resume s (fin (handle n ρ κ ds bs o))

def answer : Mode → List Frame → Option Out
  | .ev n ρ κ e, s => resume s (eval n ρ κ e)
  | .ap o, s => resume s o

theorem eval_group (n : Nat) (ρ : List Nat) (κ : List Lab) (ds : List Sig) (bs : List Expr)
    (e : Expr) :
    eval n ρ κ (.group ds bs e) = fin (handle n ρ κ ds bs (eval n ρ (mk ρ κ ds bs ++ κ) e)) := by
  rcases ht : eval n ρ (mk ρ κ ds bs ++ κ) e with _ | ⟨_ | ⟨j, vs, k⟩ | _⟩ <;>
    cases n <;> simp only [eval, ht, handle, fin]
  all_goals
    rcases hb : bs[j]? with _ | b <;> simp only []
    all_goals (repeat' split) <;> simp_all

theorem step_answer (m : Mode) (s : List Frame) :
    answer (step m s).1 (step m s).2 = answer m s := by
  cases m with
  | ap o =>
    cases s with
    | nil => rfl
    | cons fr s =>
      cases fr with
      | bind n ρ κ e => rcases o with _ | ⟨_ | _ | _⟩ <;> rfl
      | ret => rfl
      | grp n ρ κ ds bs =>
        simp only [step, answer, resume]
        cases handle n ρ κ ds bs o <;> rfl
  | ev n ρ κ e =>
    cases e with
    | ret a => simp only [step, answer, eval]; rcases a.get ρ <;> rfl
    | add a b e =>
      simp only [step, answer, eval]
      rcases a.get ρ with _ | x <;> rcases b.get ρ with _ | y <;> rfl
    | lets as e =>
      simp only [step, answer, eval]
      rcases gets ρ as with _ | vs <;> rfl
    | bind e₁ e₂ =>
      simp only [step, answer, eval, resume]
      rcases eval n ρ κ e₁ with _ | ⟨_ | _ | _⟩ <;> rfl
    | case a z c =>
      simp only [step, answer, eval]
      rcases a.get ρ with _ | _ | v <;> rfl
    | group ds bs e => simp only [step, answer, resume, eval_group]
    | call f as =>
      cases n with
      | zero =>
        simp only [step, answer, eval]
        rcases gets ρ as with _ | vs <;> rcases κ[f]? with _ | ⟨ρ', κ', ds, bs, i⟩ | _ <;> rfl
      | succ m =>
        simp only [step, answer, eval]
        rcases gets ρ as with _ | vs <;> rcases κ[f]? with _ | ⟨ρ', κ', ds, bs, i⟩ | _ <;>
          try rfl
        rcases hb : bs[i]? with _ | b
        · simp only [hb]
        · by_cases hv : vs.length = arity ds i <;> simp [hb, hv, resume]
    | jump j as =>
      cases n <;> simp only [step, answer, eval] <;> rcases gets ρ as <;> rfl

theorem exec_answer : ∀ (g : Nat) (m : Mode) (s : List Frame) (o : Option Out),
    exec g m s = some o → o = answer m s
  | 0, _, _, _, h => by simp [exec] at h
  | g + 1, .ap o', [], o, h => by
    simp only [exec, Option.some.injEq] at h
    subst h; rfl
  | g + 1, .ap o', fr :: s, o, h => by
    simp only [exec] at h
    rw [exec_answer g _ _ o h, step_answer]
  | g + 1, .ev n ρ κ e, s, o, h => by
    simp only [exec] at h
    rw [exec_answer g _ _ o h, step_answer]

def start (n : Nat) (e : Expr) : Mode × List Frame := (.ev n [] [] e, [.ret])

theorem exec_run {g n : Nat} {e : Expr} {o : Option Out}
    (h : exec g (start n e).1 (start n e).2 = some o) : o = run n e := by
  rw [exec_answer g _ _ o h]; rfl

end Checkmate
