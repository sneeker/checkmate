import Checkmate.Check

namespace Checkmate

def scope (k : Nat) : Option Out → Option Out
  | some (.jmp j vs n) => if j < k then some .err else some (.jmp (j - k) vs n)
  | r => r

def enter (k : Nat) (vs ρf : List Nat) (κf : List Lab) (ds : List Sig) (bs : List Expr) (j : Nat)
    (b : Expr) : Option Out :=
  if vs.length = arity ds j then ap (eval k (vs ++ ρf) (mk ρf κf ds bs ++ κf) b) else some .err

theorem get_lt {α} {xs l : List α} {i : Nat} (h : i < xs.length) : (xs ++ l)[i]? = xs[i]? :=
  List.getElem?_append_left h

theorem get_ge {α} {xs l : List α} {i : Nat} (h : xs.length ≤ i) :
    (xs ++ l)[i]? = l[i - xs.length]? :=
  List.getElem?_append_right h

theorem mk_len (ρ : List Nat) (κ : List Lab) (ds : List Sig) (bs : List Expr) :
    (mk ρ κ ds bs).length = bs.length := by
  simp [mk]

theorem mk_lt {ρ κ ds bs} {l : List Lab} {i : Nat} (h : i < bs.length) :
    (mk ρ κ ds bs ++ l)[i]? = some (if isJoin ds i then .jn else .fn ρ κ ds bs i) := by
  rw [get_lt (by simpa [mk_len] using h)]; simp [mk, h]

theorem mk_ge {ρ κ ds bs} {l : List Lab} {i : Nat} (h : bs.length ≤ i) :
    (mk ρ κ ds bs ++ l)[i]? = l[i - bs.length]? := by
  rw [get_ge (by simpa [mk_len] using h), mk_len]

theorem isJoin_of {ds : List Sig} {i : Nat} {d : Sig} (h : ds[i]? = some d) : isJoin ds i = d.join := by
  simp [isJoin, h]

theorem arity_of {ds : List Sig} {i : Nat} {d : Sig} (h : ds[i]? = some d) : arity ds i = d.arity := by
  simp [arity, h]

theorem cvt_len (ds ds' : List Sig) : (cvt ds ds').length = min ds.length ds'.length := by
  simp [cvt]

theorem cvt_lt {ds ds' : List Sig} {l : List Bool} {i : Nat} {d d' : Sig} (h : ds[i]? = some d)
    (h' : ds'[i]? = some d') : (cvt ds ds' ++ l)[i]? = some (!d.join && d'.join) := by
  have hi : i < ds.length := by
    rcases Nat.lt_or_ge i ds.length with hi | hi
    · exact hi
    · simp [List.getElem?_eq_none_iff.mpr hi] at h
  have hi' : i < ds'.length := by
    rcases Nat.lt_or_ge i ds'.length with hi' | hi'
    · exact hi'
    · simp [List.getElem?_eq_none_iff.mpr hi'] at h'
  rw [get_lt (by rw [cvt_len]; omega)]
  simp [cvt, List.getElem?_zipWith, h, h']

theorem cvt_ge {ds ds' : List Sig} {l : List Bool} {i : Nat} (h : ds.length = ds'.length)
    (hi : ds.length ≤ i) : (cvt ds ds' ++ l)[i]? = l[i - ds.length]? := by
  rw [get_ge (by rw [cvt_len]; omega), cvt_len]; simp [h]

theorem gets_lits (ρ vs : List Nat) : gets ρ (vs.map .lit) = some vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [gets] at ih ⊢
    rw [List.map_cons, List.mapM_cons, ih]; rfl

def Mem (σ tl : List Bool) (jl : Nat) (d d' : Sig) (b b' : Expr) : Prop :=
  (d.join = false ∧ d'.join = false ∧ ok σ [] 0 b b' = true) ∨
  (d.join = false ∧ d'.join = true ∧ ok σ tl 0 b b' = true) ∨
  (d.join = true ∧ d'.join = true ∧ ok σ tl jl b b' = true)

theorem oks_len {σ tl jl} : ∀ {ds ds' : List Sig} {bs bs' : List Expr},
    oks σ tl jl ds ds' bs bs' = true →
      ds.length = bs.length ∧ ds'.length = bs.length ∧ bs'.length = bs.length := by
  intro ds ds' bs
  induction bs generalizing ds ds' with
  | nil => intro bs' h; cases ds <;> cases ds' <;> cases bs' <;> simp_all [oks]
  | cons b bs ih =>
    intro bs' h
    cases ds <;> cases ds' <;> cases bs' <;> simp only [oks, Bool.and_eq_true] at h <;>
      (try contradiction)
    have := ih h.2
    simp [this.1, this.2.1, this.2.2]

theorem oks_get {σ tl jl} : ∀ {ds ds' : List Sig} {bs bs' : List Expr} {j : Nat} {b : Expr},
    oks σ tl jl ds ds' bs bs' = true → bs[j]? = some b →
      ∃ d d' b', ds[j]? = some d ∧ ds'[j]? = some d' ∧ bs'[j]? = some b' ∧
        d.arity = d'.arity ∧ Mem σ tl jl d d' b b' := by
  intro ds ds' bs
  induction bs generalizing ds ds' with
  | nil => intro bs' j b _ hb; simp at hb
  | cons c cs ih =>
    intro bs' j b h hb
    cases ds <;> cases ds' <;> cases bs' <;> simp only [oks, Bool.and_eq_true] at h <;>
      (try contradiction)
    rename_i d ds d' ds' c' cs'
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
      subst hb
      refine ⟨d, d', c', rfl, rfl, rfl, by simpa using h.1.1, ?_⟩
      have hm := h.1.2
      unfold Mem
      cases hd : d.join <;> cases hd' : d'.join <;> simp only [hd, hd'] at hm <;> simp_all
    | succ j => simpa using ih h.2 (by simpa using hb)

theorem oks_none {σ tl jl} {ds ds' : List Sig} {bs bs' : List Expr} {j : Nat}
    (h : oks σ tl jl ds ds' bs bs' = true) (hb : bs[j]? = none) : bs'[j]? = none := by
  rw [List.getElem?_eq_none_iff] at hb ⊢
  rw [(oks_len h).2.2]; exact hb

mutual

theorem ok_mono : ∀ (e e' : Expr) (σ tl : List Bool) (jl jl' : Nat), jl ≤ jl' →
    ok σ tl jl e e' = true → ok σ tl jl' e e' = true
  | .ret _, e', _, _, _, _, _, h => by cases e' <;> simp_all [ok]
  | .add _ _ e, e', _, _, _, _, hle, h => by
    cases e' <;> simp only [ok, Bool.and_eq_true] at h ⊢
    all_goals first | contradiction | exact ⟨h.1, ok_mono e _ _ _ _ _ hle h.2⟩
  | .lets _ e, e', _, _, _, _, hle, h => by
    cases e' <;> simp only [ok, Bool.and_eq_true] at h ⊢
    all_goals first | contradiction | exact ⟨h.1, ok_mono e _ _ _ _ _ hle h.2⟩
  | .bind e₁ e₂, e', _, _, _, _, hle, h => by
    cases e' <;> simp only [ok, Bool.and_eq_true] at h ⊢
    all_goals first | contradiction |
      exact ⟨ok_mono e₁ _ _ _ _ _ hle h.1, ok_mono e₂ _ _ _ _ _ hle h.2⟩
  | .case _ z s, e', _, _, _, _, hle, h => by
    cases e' <;> simp only [ok, Bool.and_eq_true] at h ⊢
    all_goals first | contradiction |
      exact ⟨⟨h.1.1, ok_mono z _ _ _ _ _ hle h.1.2⟩, ok_mono s _ _ _ _ _ hle h.2⟩
  | .group ds bs e, e', _, _, _, _, hle, h => by
    cases e' <;> simp only [ok, Bool.and_eq_true] at h ⊢
    all_goals first | contradiction |
      exact ⟨oks_mono ds _ bs _ _ _ _ _ (by omega) h.1, ok_mono e _ _ _ _ _ (by omega) h.2⟩
  | .call _ _, e', _, _, _, _, _, h => by
    cases e' <;> simp only [ok, Bool.and_eq_true] at h ⊢
    all_goals first | contradiction | exact h
  | .jump _ _, e', _, _, _, _, hle, h => by
    cases e' <;> simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    all_goals first | contradiction | exact ⟨⟨h.1.1, by omega⟩, h.2⟩

theorem oks_mono : ∀ (ds ds' : List Sig) (bs bs' : List Expr) (σ tl : List Bool) (jl jl' : Nat),
    jl ≤ jl' → oks σ tl jl ds ds' bs bs' = true → oks σ tl jl' ds ds' bs bs' = true
  | [], ds', [], bs', _, _, _, _, _, h => by cases ds' <;> cases bs' <;> simp_all [oks]
  | [], _, _ :: _, _, _, _, _, _, _, h => by simp [oks] at h
  | _ :: _, _, [], _, _, _, _, _, _, h => by
    rename_i ds' bs'; cases ds' <;> cases bs' <;> simp [oks] at h
  | d :: ds, ds', b :: bs, bs', _, _, _, _, hle, h => by
    cases ds' <;> cases bs' <;> simp only [oks, Bool.and_eq_true] at h ⊢ <;> (try contradiction)
    refine ⟨⟨h.1.1, ?_⟩, oks_mono ds _ bs _ _ _ _ _ hle h.2⟩
    have hm := h.1.2
    split at hm <;> first | exact hm | exact ok_mono b _ _ _ _ _ hle hm

end

inductive Rel : List Bool → List Lab → List Lab → Prop where
  | nil : Rel [] [] []
  | grp {σ κ κ' ρ ds ds' bs bs' tl jl} : oks (cvt ds ds' ++ σ) tl jl ds ds' bs bs' = true →
      Rel σ κ κ' → Rel (cvt ds ds' ++ σ) (mk ρ κ ds bs ++ κ) (mk ρ κ' ds' bs' ++ κ')

def Sub (tl σ : List Bool) : Prop := ∀ i : Nat, tl[i]? = some true → σ[i]? = some true

def R (σ tl : List Bool) (jl n : Nat) (κ : List Lab) (o o' : Option Out) : Prop :=
  (∃ i vs k ρf κf ds bs j b, o' = some (.jmp i vs k) ∧ tl[i]? = some true ∧
      κ[i]? = some (.fn ρf κf ds bs j) ∧ bs[j]? = some b ∧ k < n ∧
      o = enter k vs ρf κf ds bs j b) ∨
  (o = o' ∧ ∀ i vs k, o' = some (.jmp i vs k) → i < jl ∧ σ[i]? ≠ some true)

theorem ap_nj (o : Option Out) (i : Nat) (vs : List Nat) (k : Nat) : ap o ≠ some (.jmp i vs k) := by
  rcases o with _ | ⟨_ | _ | _⟩ <;> simp [ap]

theorem enter_nj {k vs ρf κf ds bs j b} (i : Nat) (vs' : List Nat) (k' : Nat) :
    enter k vs ρf κf ds bs j b ≠ some (.jmp i vs' k') := by
  unfold enter; split
  · exact ap_nj _ _ _ _
  · simp

theorem ap_id {o : Option Out} (h : ∀ i vs k, o ≠ some (.jmp i vs k)) : ap o = o := by
  rcases o with _ | ⟨_ | ⟨i, vs, k⟩ | _⟩ <;> simp [ap]
  exact h i vs k rfl

theorem scope_id {o : Option Out} (k : Nat) (h : ∀ i vs k, o ≠ some (.jmp i vs k)) :
    scope k o = o := by
  rcases o with _ | ⟨_ | ⟨i, vs, k⟩ | _⟩ <;> simp [scope]
  exact (h i vs k rfl).elim

theorem R.refl {σ tl jl n κ} {o : Option Out} (h : ∀ i vs k, o ≠ some (.jmp i vs k)) :
    R σ tl jl n κ o o :=
  Or.inr ⟨rfl, fun i vs k e => absurd e (h i vs k)⟩

theorem R.mono {σ tl jl n m κ o o'} (h : R σ tl jl n κ o o') (hle : n ≤ m) :
    R σ tl jl m κ o o' := by
  rcases h with ⟨i, vs, k, ρf, κf, ds, bs, j, b, h1, h2, h3, h4, h5, h6⟩ | h
  · exact Or.inl ⟨i, vs, k, ρf, κf, ds, bs, j, b, h1, h2, h3, h4, by omega, h6⟩
  · exact Or.inr h

theorem R.nil {σ jl n κ o o'} (h : R σ [] jl n κ o o') : o = o' := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, h2, _⟩ | ⟨h, _⟩
  · simp at h2
  · exact h

theorem R.nj {σ tl n κ o o'} (h : R σ tl 0 n κ o o') : ∀ i vs k, o ≠ some (.jmp i vs k) := by
  intro i vs k e
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h6⟩ | ⟨h1, h2⟩
  · exact enter_nj _ _ _ (h6 ▸ e)
  · exact absurd (h2 i vs k (h1 ▸ e)).1 (Nat.not_lt_zero _)

theorem Sub.nil (σ : List Bool) : Sub [] σ := by
  unfold Sub; intro i h; simp at h

theorem Sub.app {tl σ} (l : List Bool) (h : Sub tl σ) : Sub (l ++ tl) (l ++ σ) := by
  unfold Sub at *; intro i hi
  by_cases hk : i < l.length
  · rw [get_lt hk] at hi ⊢; exact hi
  · rw [get_ge (by omega)] at hi ⊢; exact h _ hi

theorem Rel.conv_at {σ κ κ'} (h : Rel σ κ κ') :
    ∀ i : Nat, σ[i]? = some true →
      ∃ ρ κf ds bs j b, κ[i]? = some (.fn ρ κf ds bs j) ∧ bs[j]? = some b ∧
        κ'[i]? = some .jn := by
  induction h with
  | nil => intro i hi; simp at hi
  | @grp σ κ κ' ρ ds ds' bs bs' tl jl hb _ ih =>
    intro i hi
    obtain ⟨l1, l2, l3⟩ := oks_len hb
    by_cases hk : i < bs.length
    · obtain ⟨b, hbi⟩ : ∃ b, bs[i]? = some b := ⟨bs[i], by simp [hk]⟩
      obtain ⟨d, d', b', hd, hd', hb', _, _⟩ := oks_get hb hbi
      rw [cvt_lt hd hd'] at hi
      simp only [Option.some.injEq, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hi
      refine ⟨ρ, κ, ds, bs, i, b, ?_, hbi, ?_⟩
      · rw [mk_lt hk, isJoin_of hd, hi.1]; rfl
      · rw [mk_lt (by omega), isJoin_of hd', hi.2]; rfl
    · rw [cvt_ge (by omega) (by omega), l1] at hi
      rw [mk_ge (by omega), mk_ge (by omega), l3]
      exact ih _ hi

theorem Rel.keep_at {σ κ κ'} (h : Rel σ κ κ') :
    ∀ i : Nat, σ[i]? ≠ some true →
      (κ[i]? = none ∧ κ'[i]? = none) ∨ (κ[i]? = some .jn ∧ κ'[i]? = some .jn) ∨
      ∃ σf ρ κf κf' ds ds' bs bs' j tl jl, κ[i]? = some (.fn ρ κf ds bs j) ∧
        κ'[i]? = some (.fn ρ κf' ds' bs' j) ∧ isJoin ds j = false ∧ isJoin ds' j = false ∧
        oks (cvt ds ds' ++ σf) tl jl ds ds' bs bs' = true ∧ Rel σf κf κf' := by
  induction h with
  | nil => intro i _; simp
  | @grp σ κ κ' ρ ds ds' bs bs' tl jl hb hr ih =>
    intro i hi
    obtain ⟨l1, l2, l3⟩ := oks_len hb
    by_cases hk : i < bs.length
    · obtain ⟨b, hbi⟩ : ∃ b, bs[i]? = some b := ⟨bs[i], by simp [hk]⟩
      obtain ⟨d, d', b', hd, hd', hb', _, hm⟩ := oks_get hb hbi
      rw [cvt_lt hd hd'] at hi
      rw [mk_lt hk, mk_lt (by omega), isJoin_of hd, isJoin_of hd']
      rcases hm with ⟨j1, j2, _⟩ | ⟨j1, j2, _⟩ | ⟨j1, j2, _⟩
      · exact Or.inr (Or.inr ⟨σ, ρ, κ, κ', ds, ds', bs, bs', i, tl, jl, by simp [j1],
          by simp [j2], by rw [isJoin_of hd, j1], by rw [isJoin_of hd', j2], hb, hr⟩)
      · simp [j1, j2] at hi
      · exact Or.inr (Or.inl ⟨by simp [j1], by simp [j2]⟩)
    · rw [cvt_ge (by omega) (by omega), l1] at hi
      rw [mk_ge (by omega), mk_ge (by omega), l3]
      exact ih _ hi

theorem scope_R {σ tl jl n κ so to} {xs : List Lab} {cv : List Bool} {k : Nat}
    (hc : cv.length = k) (hx : xs.length = k)
    (hk : ∀ i vs k1, to = some (.jmp i vs k1) → k ≤ i)
    (h : R (cv ++ σ) (cv ++ tl) (jl + k) n (xs ++ κ) so to) :
    R σ tl jl n κ (scope k so) (scope k to) := by
  rcases h with ⟨i, vs, k1, ρf, κf, ds, bs, j, b, h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2⟩
  · have hi := hk i vs k1 h1
    rw [get_ge (by omega), hc] at h2
    rw [get_ge (by omega), hx] at h3
    refine Or.inl ⟨i - k, vs, k1, ρf, κf, ds, bs, j, b, ?_, h2, h3, h4, h5, ?_⟩
    · simp [h1, scope, show ¬ i < k by omega]
    · rw [h6, scope_id _ (enter_nj)]
  · subst h1
    rcases so with _ | ⟨_ | ⟨i, vs, k1⟩ | _⟩
    · exact R.refl (by simp [scope])
    · exact R.refl (by simp [scope])
    · have hi := hk i vs k1 rfl
      refine Or.inr ⟨rfl, ?_⟩
      intro i' vs' k' e
      simp [scope, show ¬ i < k by omega] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      have := h2 i vs k1 rfl
      rw [get_ge (by omega), hc] at this
      exact ⟨by omega, this.2⟩
    · exact R.refl (by simp [scope])

theorem group_eq {n ρ κ ds bs e}
    (h : ∀ i vs k, eval n ρ (mk ρ κ ds bs ++ κ) e = some (.jmp i vs k) → bs.length ≤ i) :
    eval n ρ κ (.group ds bs e) = scope bs.length (eval n ρ (mk ρ κ ds bs ++ κ) e) := by
  rcases ht : eval n ρ (mk ρ κ ds bs ++ κ) e with _ | ⟨_ | ⟨i, vs, k⟩ | _⟩ <;>
    cases n <;> simp only [eval, ht, scope]
  all_goals
    have hi := h i vs k ht
    simp [show ¬ i < bs.length by omega]

theorem main : ∀ (n : Nat) (e e' : Expr) (σ tl : List Bool) (jl : Nat) (ρ : List Nat)
    (κ κ' : List Lab), ok σ tl jl e e' = true → Sub tl σ → Rel σ κ κ' →
    R σ tl jl n κ (eval n ρ κ e) (eval n ρ κ' e')
  | n, .ret a, e', σ, tl, jl, ρ, κ, κ', h, hs, hr => by
    cases e' with
    | ret a' =>
      simp only [ok, beq_iff_eq] at h; subst h
      simp only [eval]
      rcases a.get ρ with _ | v <;> exact R.refl (by simp)
    | _ => simp [ok] at h
  | n, .add a b e, e', σ, tl, jl, ρ, κ, κ', h, hs, hr => by
    cases e' with
    | add a' b' e' =>
      simp only [ok, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, h⟩ := h
      simp only [eval]
      rcases a.get ρ with _ | x <;> rcases b.get ρ with _ | y <;> dsimp only
      all_goals first | exact R.refl (by simp) | exact main n e e' σ tl jl _ κ κ' h hs hr
    | _ => simp [ok] at h
  | n, .lets as e, e', σ, tl, jl, ρ, κ, κ', h, hs, hr => by
    cases e' with
    | lets as' e' =>
      simp only [ok, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      simp only [eval]
      rcases gets ρ as with _ | vs <;> dsimp only
      · exact R.refl (by simp)
      · exact main n e e' σ tl jl _ κ κ' h hs hr
    | _ => simp [ok] at h
  | n, .bind e₁ e₂, e', σ, tl, jl, ρ, κ, κ', h, hs, hr => by
    cases e' with
    | bind e₁' e₂' =>
      simp only [ok, Bool.and_eq_true] at h
      have h1 := main n e₁ e₁' σ [] jl ρ κ κ' h.1 (Sub.nil σ) hr
      have hq := h1.nil
      rcases h1 with ⟨i, _, _, _, _, _, _, _, _, _, h2, _⟩ | ⟨_, hj⟩
      · simp at h2
      simp only [eval]
      rw [hq]
      rcases ht : eval n ρ κ' e₁' with _ | ⟨v | ⟨i, vs, k⟩ | _⟩ <;> dsimp only
      · exact R.refl (by simp)
      · exact main n e₂ e₂' σ tl jl _ κ κ' h.2 hs hr
      · exact Or.inr ⟨rfl, fun i' vs' k' e => by
          simp only [Option.some.injEq, Out.jmp.injEq] at e
          obtain ⟨rfl, rfl, rfl⟩ := e
          exact hj i vs k ht⟩
      · exact R.refl (by simp)
    | _ => simp [ok] at h
  | n, .case a z s, e', σ, tl, jl, ρ, κ, κ', h, hs, hr => by
    cases e' with
    | case a' z' s' =>
      simp only [ok, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, hz⟩, hs'⟩ := h
      simp only [eval]
      rcases a.get ρ with _ | _ | v <;> dsimp only
      · exact R.refl (by simp)
      · exact main n z z' σ tl jl _ κ κ' hz hs hr
      · exact main n s s' σ tl jl _ κ κ' hs' hs hr
    | _ => simp [ok] at h
  | n, .group ds bs e, e', σ, tl, jl, ρ, κ, κ', h, hs, hr => by
    cases e' with
    | group ds' bs' e' =>
      simp only [ok, Bool.and_eq_true] at h
      obtain ⟨hbs, he⟩ := h
      obtain ⟨l1, l2, l3⟩ := oks_len hbs
      have hcv : (cvt ds ds').length = bs.length := by rw [cvt_len]; omega
      have hrel : Rel (cvt ds ds' ++ σ) (mk ρ κ ds bs ++ κ) (mk ρ κ' ds' bs' ++ κ') :=
        Rel.grp hbs hr
      have H := main n e e' (cvt ds ds' ++ σ) (cvt ds ds' ++ tl) (jl + bs.length) ρ _ _ he
        (hs.app _) hrel
      by_cases hz : ∃ i vs k, eval n ρ (mk ρ κ' ds' bs' ++ κ') e' = some (.jmp i vs k) ∧
          i < bs.length
      · obtain ⟨i, vs, k, ht, hi⟩ := hz
        obtain ⟨b, hb⟩ : ∃ b, bs[i]? = some b := ⟨bs[i], by simp [hi]⟩
        obtain ⟨d, d', b', hd, hd', hb', har, hm⟩ := oks_get hbs hb
        have hok : ok (cvt ds ds' ++ σ) [] 0 (.ret (.lit 0)) (.ret (.lit 0)) = true := by simp [ok]
        rcases H with ⟨i', vs', k', ρf, κf, dsf, bsf, j, bf, h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2⟩
        · rw [ht] at h1
          simp only [Option.some.injEq, Out.jmp.injEq] at h1
          obtain ⟨rfl, rfl, rfl⟩ := h1
          rw [cvt_lt hd hd'] at h2
          simp only [Option.some.injEq, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
            Bool.not_true] at h2
          rw [mk_lt hi, isJoin_of hd, h2.1] at h3
          simp only [Bool.false_eq_true, if_false, Option.some.injEq, Lab.fn.injEq] at h3
          obtain ⟨e1, e2, e3, e4, e5⟩ := h3
          subst e1 e2 e3 e4 e5
          rw [hb] at h4
          simp only [Option.some.injEq] at h4
          subst h4
          have hbody : ok (cvt ds ds' ++ σ) (cvt ds ds' ++ tl) 0 b b' = true := by
            rcases hm with ⟨_, _, _⟩ | ⟨_, _, hm⟩ | ⟨_, _, _⟩ <;> first | exact hm | simp_all
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          have hsrc : eval (m + 1) ρ κ (.group ds bs e) = enter k vs ρ κ ds bs i b := by
            rw [group_eq (fun i vs k e => absurd (h6 ▸ e) (enter_nj _ _ _)), h6,
              scope_id _ enter_nj]
          rw [hsrc]
          have htg : eval (m + 1) ρ κ' (.group ds' bs' e') =
              if vs.length = arity ds' i then
                eval (min k m) ρ κ' (.group ds' bs' (.lets (vs.map .lit) b')) else some .err := by
            simp only [eval, ht, hb', isJoin_of hd', h2.2, if_true]
          have hae : arity ds i = arity ds' i := by rw [arity_of hd, arity_of hd', har]
          rw [htg, ← hae, show min k m = k by omega]
          unfold enter
          by_cases hv : vs.length = arity ds i
          · simp only [hv, if_true]
            have Hb := main k b b' (cvt ds ds' ++ σ) (cvt ds ds' ++ tl) 0 (vs ++ ρ) _ _ hbody
              (hs.app _) hrel
            rw [ap_id Hb.nj]
            have Hs := main k (.group ds bs (.lets (vs.map .lit) b))
              (.group ds' bs' (.lets (vs.map .lit) b')) σ tl jl ρ κ κ' (by
                simp only [ok, Bool.and_eq_true]
                exact ⟨hbs, by simp, ok_mono _ _ _ _ 0 _ (by omega) hbody⟩) hs hr
            have hs2 : eval k ρ κ (.group ds bs (.lets (vs.map .lit) b)) =
                eval k (vs ++ ρ) (mk ρ κ ds bs ++ κ) b := by
              rw [group_eq (fun i vs' k' e => by
                simp only [eval, gets_lits] at e
                exact absurd e (Hb.nj _ _ _))]
              simp only [eval, gets_lits]
              exact scope_id _ Hb.nj
            rw [hs2] at Hs
            exact Hs.mono (by omega)
          · simp only [hv, if_false]
            exact R.refl (by simp)
        · have hsrc := h1.trans ht
          rcases hm with ⟨j1, j2, _⟩ | ⟨j1, j2, _⟩ | ⟨j1, j2, hbody⟩
          · cases n <;> simp only [eval, hsrc, ht, hb, hb', isJoin_of hd, isJoin_of hd', j1, j2] <;>
              exact R.refl (by simp)
          · have := (h2 i vs k ht).2
            rw [cvt_lt hd hd', j1, j2] at this
            simp at this
          · cases n with
            | zero =>
              simp only [eval, hsrc, ht, hb, hb', isJoin_of hd, isJoin_of hd', j1, j2, if_true]
              exact R.refl (by simp)
            | succ m =>
              simp only [eval, hsrc, ht, hb, hb', isJoin_of hd, isJoin_of hd', j1, j2, if_true,
                arity_of hd, arity_of hd', har]
              split
              · exact (main (min k m) _ _ σ tl jl ρ κ κ' (by
                  simp only [ok, Bool.and_eq_true]; exact ⟨hbs, by simp, hbody⟩) hs hr).mono
                  (by omega)
              · exact R.refl (by simp)
      · have hn' : ∀ i vs k, eval n ρ (mk ρ κ' ds' bs' ++ κ') e' = some (.jmp i vs k) →
            bs'.length ≤ i := by
          intro i vs k e
          refine Nat.le_of_not_lt (fun hlt => hz ⟨i, vs, k, e, by omega⟩)
        have hn : ∀ i vs k, eval n ρ (mk ρ κ ds bs ++ κ) e = some (.jmp i vs k) →
            bs.length ≤ i := by
          intro i vs k e
          rcases H with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h6⟩ | ⟨h1, _⟩
          · exact absurd (h6 ▸ e) (enter_nj _ _ _)
          · exact Nat.le_of_not_lt (fun hlt => hz ⟨i, vs, k, by rw [← h1]; exact e, hlt⟩)
        rw [group_eq hn, group_eq hn', l3]
        exact scope_R hcv (mk_len _ _ _ _) (fun i vs k e => by rw [← l3]; exact hn' i vs k e) H
    | _ => simp [ok] at h
  | n, .call f as, e', σ, tl, jl, ρ, κ, κ', h, hs, hr => by
    cases e' with
    | call f' as' =>
      simp only [ok, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
      obtain ⟨⟨rfl, rfl⟩, hf⟩ := h
      rcases hr.keep_at f hf with ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨σf, ρf, κf, κf', ds, ds', bs, bs', j, tl', jl', h1, h2, j1, j2, hbs, hrf⟩
      · rcases hv : gets ρ as with _ | vs <;> cases n <;> simp only [eval, h1, h2, hv] <;>
          exact R.refl (by simp)
      · rcases hv : gets ρ as with _ | vs <;> cases n <;> simp only [eval, h1, h2, hv] <;>
          exact R.refl (by simp)
      · cases n with
        | zero =>
          rcases hv : gets ρ as with _ | vs <;> simp only [eval, h1, h2, hv] <;>
            exact R.refl (by simp)
        | succ m =>
          rcases hv : gets ρ as with _ | vs
          · simp only [eval, h1, h2, hv]; exact R.refl (by simp)
          · simp only [eval, h1, h2, hv]
            rcases hb : bs[j]? with _ | b
            · rw [oks_none hbs hb]; exact R.refl (by simp)
            · obtain ⟨d, d', b', hd, hd', hb', har, hm⟩ := oks_get hbs hb
              rw [hb']; dsimp only
              rw [arity_of hd, arity_of hd', har]
              have hbody : ok (cvt ds ds' ++ σf) [] 0 b b' = true := by
                rw [isJoin_of hd] at j1; rw [isJoin_of hd'] at j2
                rcases hm with ⟨_, _, hm⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> first | exact hm | simp_all
              split
              · rw [(main m b b' _ [] 0 (vs ++ ρf) _ _ hbody (Sub.nil _) (Rel.grp hbs hrf)).nil]
                exact R.refl (ap_nj _)
              · exact R.refl (by simp)
    | jump f' as' =>
      simp only [ok, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, htl⟩ := h
      obtain ⟨ρf, κf, ds, bs, j, b, h1, hb, _⟩ := hr.conv_at f (hs f htl)
      cases n with
      | zero =>
        rcases hv : gets ρ as with _ | vs <;> simp only [eval, h1, hv] <;> exact R.refl (by simp)
      | succ m =>
        rcases hv : gets ρ as with _ | vs
        · simp only [eval, h1, hv]; exact R.refl (by simp)
        · simp only [eval, h1, hv, hb]
          exact Or.inl ⟨f, vs, m, ρf, κf, ds, bs, j, b, rfl, htl, h1, hb, by omega, rfl⟩
    | _ => simp [ok] at h
  | n, .jump j as, e', σ, tl, jl, ρ, κ, κ', h, hs, hr => by
    cases e' with
    | jump j' as' =>
      simp only [ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, hj⟩, hσ⟩ := h
      rcases hv : gets ρ as with _ | vs <;> cases n <;> simp only [eval, hv]
      all_goals refine Or.inr ⟨rfl, fun i' vs' k' e => ?_⟩
      all_goals simp only [Option.some.injEq, Out.jmp.injEq, reduceCtorEq] at e
      all_goals exact ⟨e.1 ▸ hj, e.1 ▸ hσ⟩
    | _ => simp [ok] at h
termination_by n e => (n, sizeOf e)

theorem check_sound {e e' : Expr} (h : check e e' = true) (n : Nat) : run n e = run n e' := by
  simp only [run]
  rw [(main n e e' [] [] 0 [] [] [] h (Sub.nil []) Rel.nil).nil]

theorem check_value {e e' : Expr} (h : check e e' = true) (v : Nat) :
    (∃ n, run n e = some (.val v)) ↔ (∃ n, run n e' = some (.val v)) := by
  simp only [check_sound h]

theorem check_diverge {e e' : Expr} (h : check e e' = true) :
    (∀ n, run n e = none) ↔ (∀ n, run n e' = none) := by
  simp only [check_sound h]

end Checkmate
