import Checkmate.Sound
import Checkmate.Move

namespace Checkmate

def callres (m : Nat) (vs : List Nat) : Lab → Option Out
  | .fn ρ κ ds bs j =>
    match bs[j]? with
    | some b => if vs.length = arity ds j then ap (eval m (vs ++ ρ) (mk ρ κ ds bs ++ κ) b) else some .err
    | none => some .err
  | .jn => some .err

def LabR (n : Nat) : Option Lab → Option Lab → Prop
  | none, none => True
  | some .jn, some .jn => True
  | some (.fn ρ κ ds bs j), some (.fn ρ' κ' ds' bs' j') =>
    ∀ m < n, ∀ vs, callres m vs (.fn ρ κ ds bs j) = callres m vs (.fn ρ' κ' ds' bs' j')
  | _, _ => False

def VR (ρ ρ' : List Nat) (vr : Nat → Nat) : Prop := ∀ i, ρ'[vr i]? = ρ[i]?

def LR (n : Nat) (κ κ' : List Lab) (lr : Nat → Option Nat) : Prop :=
  ∀ i i', lr i = some i' → LabR n κ[i]? κ'[i']?

def RO (lr : Nat → Option Nat) : Option Out → Option Out → Prop
  | none, none => True
  | some (.val v), some (.val v') => v = v'
  | some .err, some .err => True
  | some (.jmp i vs k), some (.jmp i' vs' k') => lr i = some i' ∧ vs = vs' ∧ k = k'
  | _, _ => False

theorem RO.refl {lr} {o : Option Out} (h : ∀ i vs k, o ≠ some (.jmp i vs k)) : RO lr o o := by
  rcases o with _ | ⟨_ | ⟨i, vs, k⟩ | _⟩ <;> simp [RO]
  exact (h i vs k rfl).elim

theorem RO.ap {lr o o'} (h : RO lr o o') : ap o = ap o' := by
  rcases o with _ | ⟨_ | _ | _⟩ <;> rcases o' with _ | ⟨_ | _ | _⟩ <;> simp_all [RO, Checkmate.ap]

theorem callres_nj (m : Nat) (vs : List Nat) (l : Lab) (i : Nat) (ws : List Nat) (k : Nat) :
    callres m vs l ≠ some (.jmp i ws k) := by
  cases l with
  | fn ρ κ ds bs j =>
    simp only [callres]; split
    · split
      · exact ap_nj _ _ _ _
      · simp
    · simp
  | jn => simp [callres]

theorem LabR.mono {n m : Nat} {a b : Option Lab} (h : LabR n a b) (hle : m ≤ n) : LabR m a b := by
  rcases a with _ | ⟨_ | _⟩ <;> rcases b with _ | ⟨_ | _⟩ <;> simp_all [LabR]
  intro k hk vs; exact h k (by omega) vs

theorem LR.mono {n m κ κ' lr} (h : LR n κ κ' lr) (hle : m ≤ n) : LR m κ κ' lr :=
  fun i i' hi => (h i i' hi).mono hle

theorem VR.push {ρ ρ' vr} (h : VR ρ ρ' vr) (vs : List Nat) :
    VR (vs ++ ρ) (vs ++ ρ') (up vr vs.length) := by
  intro i
  unfold up
  by_cases hi : i < vs.length
  · simp only [hi, if_true]; rw [get_lt hi, get_lt hi]
  · simp only [hi, if_false]
    rw [get_ge (by omega), get_ge (by omega), show vr (i - vs.length) + vs.length - vs.length =
      vr (i - vs.length) by omega]
    exact h _

theorem VR.push' {ρ ρ' vr a} (h : VR ρ ρ' vr) (vs : List Nat) (ha : vs.length = a) :
    VR (vs ++ ρ) (vs ++ ρ') (up vr a) := ha ▸ h.push vs

theorem VR.fn {ρ ρ' vr} (h : VR ρ ρ' vr) (ws vs : List Nat) :
    VR (ws ++ ρ) (ws ++ (vs ++ ρ')) (vfun vr ws.length vs.length) := by
  intro i
  unfold vfun up
  by_cases hi : i < ws.length
  · simp only [hi, if_true]; rw [get_lt hi, get_lt hi]
  · simp only [hi, if_false]
    rw [get_ge (by omega), get_ge (by omega), get_ge (by omega),
      show vr (i - ws.length) + vs.length + ws.length - ws.length - vs.length = vr (i - ws.length)
        by omega]
    exact h _

theorem atom_ren {ρ ρ' vr} (h : VR ρ ρ' vr) (a : Atom) : (a.ren vr).get ρ' = a.get ρ := by
  cases a <;> simp [Atom.ren, Atom.get, h _]

theorem gets_ren {ρ ρ' vr} (h : VR ρ ρ' vr) (as : List Atom) :
    gets ρ' (as.map (·.ren vr)) = gets ρ as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [gets] at ih ⊢
    rw [List.map_cons, List.mapM_cons, List.mapM_cons, atom_ren h, ih]

theorem ren_lits (vr : Nat → Nat) (vs : List Nat) : (vs.map Atom.lit).map (·.ren vr) = vs.map .lit := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [Atom.ren]

theorem mvs_get {vr lr} : ∀ {ds : List Sig} {bs bs' : List Expr}, mvs vr lr ds bs bs' = true →
    ds.length = bs.length ∧ bs'.length = bs.length ∧
    ∀ (j : Nat) (b : Expr), bs[j]? = some b → ∃ b' d, bs'[j]? = some b' ∧ ds[j]? = some d ∧
      mv (up vr d.arity) lr b b' = true := by
  intro ds bs
  induction bs generalizing ds with
  | nil => intro bs' h; cases ds <;> cases bs' <;> simp_all [mvs]
  | cons b bs ih =>
    intro bs' h
    cases ds <;> cases bs' <;> simp only [mvs, Bool.and_eq_true] at h <;> (try contradiction)
    rename_i d ds b' bs'
    obtain ⟨l1, l2, h3⟩ := ih h.2
    refine ⟨by simp [l1], by simp [l2], ?_⟩
    intro j c hc
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc; subst hc
      exact ⟨b', d, rfl, rfl, h.1⟩
    | succ j => simpa using h3 j c (by simpa using hc)

def Wrap (vr : Nat → Nat) (le lg : Nat → Option Nat) (df : Sig) (r : Option (Nat × Expr))
    (j i : Nat) (d : Sig) (b b' : Expr) : Prop :=
  match r with
  | some (q, fb') =>
    if j + i = q then ∃ gb', b' = .group [df] [fb'] gb' ∧ mv (up vr d.arity) lg b gb' = true
    else mv (up vr d.arity) le b b' = true
  | none => mv (up vr d.arity) le b b' = true

def Spec (vr : Nat → Nat) (le lg : Nat → Option Nat) (df : Sig) (ds : List Sig)
    (bs bs' : List Expr) (i : Nat) (r : Option (Nat × Expr)) : Prop :=
  ds.length = bs.length ∧ bs'.length = bs.length ∧
    (∀ q fb', r = some (q, fb') → i ≤ q ∧ q < i + bs.length) ∧
    ∀ (j : Nat) (b : Expr), bs[j]? = some b → ∃ b' d, bs'[j]? = some b' ∧ ds[j]? = some d ∧
      Wrap vr le lg df r j i d b b'

theorem mvq_spec {vr le lg df} : ∀ {ds : List Sig} {bs bs' : List Expr} {i : Nat}
    {r : Option (Nat × Expr)}, mvq vr le lg df ds bs bs' i = some r →
    Spec vr le lg df ds bs bs' i r := by
  intro ds bs
  induction bs generalizing ds with
  | nil =>
    intro bs' i r h
    cases ds <;> cases bs' <;> simp only [mvq, Option.some.injEq, reduceCtorEq] at h
    subst h
    simp [Spec]
  | cons b bs ih =>
    intro bs' i r h
    cases ds <;> cases bs' <;> simp only [mvq, reduceCtorEq] at h
    rename_i d ds b' bs'
    have reg : ∀ r', mvq vr le lg df ds bs bs' (i + 1) = some r' → r = r' →
        mv (up vr d.arity) le b b' = true → Spec vr le lg df (d :: ds) (b :: bs) (b' :: bs') i r :=
      fun r' hr' hrr hb => by
        obtain ⟨l1, l2, hq, hj⟩ := ih hr'
        subst hrr
        refine ⟨by simp [l1], by simp [l2], fun q fb' e => ?_, fun j c hc => ?_⟩
        · have := hq q fb' e; simp; omega
        · cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hc; subst hc
            refine ⟨b', d, rfl, rfl, ?_⟩
            rcases r with _ | ⟨q, fb'⟩
            · exact hb
            · have := hq q fb' rfl
              simp only [Wrap]
              rw [if_neg (by omega)]; exact hb
          | succ j =>
            obtain ⟨c', d', h1, h2, h3⟩ := hj j c (by simpa using hc)
            refine ⟨c', d', by simpa using h1, by simpa using h2, ?_⟩
            rcases r with _ | ⟨q, fb'⟩
            · exact h3
            · simp only [Wrap] at h3 ⊢
              rw [show j + 1 + i = j + (i + 1) by omega]; exact h3
    split at h
    · rename_i fb' hw hrest
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨l1, l2, _, hj⟩ := ih hrest
      split at hw
      · rename_i df' fb'' gb'
        split at hw
        · rename_i hc
          simp only [Option.some.injEq] at hw
          subst hw
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨rfl, hg⟩ := hc
          refine ⟨by simp [l1], by simp [l2], fun q fb' e => ?_, fun j c hc => ?_⟩
          · simp only [Option.some.injEq, Prod.mk.injEq] at e; simp; omega
          · cases j with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hc; subst hc
              refine ⟨_, d, rfl, rfl, ?_⟩
              simp only [Wrap, Nat.zero_add, if_true]
              exact ⟨gb', rfl, hg⟩
            | succ j =>
              obtain ⟨c', d', h1, h2, h3⟩ := hj j c (by simpa using hc)
              refine ⟨c', d', by simpa using h1, by simpa using h2, ?_⟩
              simp only [Wrap] at h3 ⊢
              rw [if_neg (by omega)]; exact h3
        · simp at hw
      · simp at hw
    · split at h
      · rename_i hb
        exact reg r h rfl hb
      · simp at h

theorem mvq_get {vr le lg df} {ds : List Sig} {bs bs' : List Expr} {q : Nat} {fb' : Expr}
    (h : mvq vr le lg df ds bs bs' 0 = some (some (q, fb'))) :
    ds.length = bs.length ∧ bs'.length = bs.length ∧ q < bs.length ∧
    ∀ (j : Nat) (b : Expr), bs[j]? = some b → ∃ b' d, bs'[j]? = some b' ∧ ds[j]? = some d ∧
      (if j = q then ∃ gb', b' = .group [df] [fb'] gb' ∧ mv (up vr d.arity) lg b gb' = true
       else mv (up vr d.arity) le b b' = true) := by
  obtain ⟨l1, l2, hq, hj⟩ := mvq_spec h
  refine ⟨l1, l2, by have := hq q fb' rfl; omega, fun j b hb => ?_⟩
  obtain ⟨b', d, h1, h2, h3⟩ := hj j b hb
  exact ⟨b', d, h1, h2, by simpa [Wrap] using h3⟩

theorem gets_len {ρ : List Nat} : ∀ {as : List Atom} {vs : List Nat}, gets ρ as = some vs →
    vs.length = as.length := by
  intro as
  induction as with
  | nil => intro vs h; simp [gets] at h; subst h; rfl
  | cons a as ih =>
    intro vs h
    simp only [gets, List.mapM_cons] at h ih
    rcases ha : a.get ρ with _ | v <;> rcases hs : as.mapM (·.get ρ) with _ | ws <;>
      simp [ha, hs] at h
    subst h
    simp [ih hs]

theorem nj_all {ds : List Sig} (h : ds.all (!·.join) = true) (i : Nat) : isJoin ds i = false := by
  unfold isJoin
  rcases hd : ds[i]? with _ | d
  · rfl
  · have := List.all_eq_true.1 h d (List.mem_of_getElem? hd)
    simpa using this

theorem group_fn {n ρ κ ds bs e} (h : ∀ i, isJoin ds i = false) :
    eval n ρ κ (.group ds bs e) = scope bs.length (eval n ρ (mk ρ κ ds bs ++ κ) e) := by
  rcases ht : eval n ρ (mk ρ κ ds bs ++ κ) e with _ | ⟨_ | ⟨i, vs, k⟩ | _⟩ <;>
    cases n <;> simp only [eval, ht, scope]
  all_goals
    rcases hb : bs[i]? with _ | b
    · have : bs.length ≤ i := by simpa using hb
      simp [show ¬ i < bs.length by omega]
    · have : i < bs.length := by
        rcases Nat.lt_or_ge i bs.length with h' | h'
        · exact h'
        · simp [List.getElem?_eq_none h'] at hb
      simp [this, h i]

theorem ap_scope (k : Nat) (o : Option Out) : ap (scope k o) = ap o := by
  rcases o with _ | ⟨_ | ⟨i, vs, m⟩ | _⟩ <;> simp only [scope]
  split <;> rfl

theorem ro_drop {lr k o o'} (h : RO (ldrop lr k) o o') : RO lr (scope 1 (scope k o)) (scope k o') := by
  rcases o with _ | ⟨_ | ⟨i, vs, m⟩ | _⟩ <;> rcases o' with _ | ⟨_ | ⟨i', vs', m'⟩ | _⟩ <;>
    simp only [RO] at h <;> simp only [scope, RO]
  · exact h
  · obtain ⟨h1, rfl, rfl⟩ := h
    unfold ldrop at h1
    by_cases hi : i < k
    · simp only [hi, if_true, Option.some.injEq] at h1; subst h1
      simp [hi]
    · simp only [hi, if_false] at h1
      by_cases he : i = k
      · simp [he] at h1
      · simp only [he, if_false, Option.map_eq_some_iff] at h1
        obtain ⟨a, ha, rfl⟩ := h1
        simp only [hi, if_false, show ¬ a + k < k by omega, show ¬ i - k < 1 by omega]
        simp [show a + k - k = a by omega, ha]

theorem kappa1 {ρ κ} {df : Sig} {fb : Expr} (h : df.join = false) :
    (mk ρ κ [df] [fb] ++ κ)[0]? = some (.fn ρ κ [df] [fb] 0) := by
  rw [mk_lt (by simp)]; simp [isJoin, h]

theorem kappa1' {ρ κ} {df : Sig} {fb : Expr} {i : Nat} (h : 0 < i) :
    (mk ρ κ [df] [fb] ++ κ)[i]? = κ[i - 1]? := by
  rw [mk_ge (by simp; omega)]; simp

def Sim (n : Nat) : Prop := ∀ (e e' : Expr) (vr : Nat → Nat) (lr : Nat → Option Nat)
  (ρ ρ' : List Nat) (κ κ' : List Lab), mv vr lr e e' = true → VR ρ ρ' vr → LR n κ κ' lr →
    RO lr (eval n ρ κ e) (eval n ρ' κ' e')

theorem grp_LR {vr lr ρ ρ' κ κ' ds bs bs'} (hm : mvs vr (lup lr bs.length) ds bs bs' = true)
    (hv : VR ρ ρ' vr) : ∀ N, (∀ m < N, Sim m) → LR N κ κ' lr →
    LR N (mk ρ κ ds bs ++ κ) (mk ρ' κ' ds bs' ++ κ') (lup lr bs.length) := by
  intro N
  induction N using Nat.strongRecOn with
  | _ N IH =>
  intro ih hl i i' h
  obtain ⟨l1, l2, hg⟩ := mvs_get hm
  unfold lup at h
  by_cases hi : i < bs.length
  · simp only [hi, if_true, Option.some.injEq] at h; subst h
    rw [mk_lt hi, mk_lt (by rw [l2]; exact hi)]
    obtain ⟨b', d, hb', hd, hmb⟩ := hg i bs[i] (List.getElem?_eq_getElem hi)
    cases hj : isJoin ds i
    · simp only [Bool.false_eq_true, if_false, LabR]
      intro m hm vs
      simp only [callres, List.getElem?_eq_getElem hi, hb']
      by_cases hvl : vs.length = arity ds i
      · simp only [hvl, if_true]
        exact RO.ap (ih m hm _ _ _ _ _ _ _ _ hmb (hv.push' vs (hvl.trans (arity_of hd)))
          (IH m hm (fun m' h' => ih m' (by omega)) (hl.mono (by omega))))
      · simp only [hvl, if_false]
    · simp [LabR]
  · simp only [hi, if_false, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    rw [mk_ge (by omega), mk_ge (by rw [l2]; omega), l2, show a + bs.length - bs.length = a by omega]
    exact hl _ _ ha

theorem single_nj {df : Sig} (h : df.join = false) (i : Nat) : isJoin [df] i = false := by
  cases i <;> simp [isJoin, h]

theorem f_lab {vr lr ρ ρ' κ κ2'} {df : Sig} {fb fb' : Expr} {a k : Nat} {vs : List Nat}
    (hfb : mv (vfun vr df.arity a) (lfun lr k) fb fb' = true) (hv : VR ρ ρ' vr)
    (hvs : vs.length = a) {N : Nat} (ih : ∀ m < N, Sim m)
    (hlow : ∀ m < N, LR m (mk ρ κ [df] [fb] ++ κ) (mk (vs ++ ρ') κ2' [df] [fb'] ++ κ2') (lfun lr k)) :
    LabR N (some (.fn ρ κ [df] [fb] 0)) (some (.fn (vs ++ ρ') κ2' [df] [fb'] 0)) := by
  simp only [LabR]
  intro m hm ws
  have har : arity [df] 0 = df.arity := by simp [arity]
  simp only [callres, List.getElem?_cons_zero, har]
  by_cases hw : ws.length = df.arity
  · simp only [hw, if_true]
    have hvr := hv.fn ws vs
    rw [hw, hvs] at hvr
    exact RO.ap (ih m hm _ _ _ _ _ _ _ _ hfb hvr (hlow m hm))
  · simp only [hw, if_false]

theorem mem_lab {vr lr ρ ρ' κ1 κ' df fb' gs gbs bs' q} {N j : Nat}
    (hq : mvq vr (ldrop lr gbs.length) (lsink lr gbs.length) df gs gbs bs' 0 = some (some (q, fb')))
    (hdf : df.join = false) (hv : VR ρ ρ' vr) (ih : ∀ m < N, Sim m)
    (hA : ∀ m < N, LR m (mk ρ κ1 gs gbs ++ κ1) (mk ρ' κ' gs bs' ++ κ') (ldrop lr gbs.length))
    (hC : ∀ m < N, ∀ vs : List Nat, vs.length = arity gs q →
      LR m (mk ρ κ1 gs gbs ++ κ1) (mk (vs ++ ρ') (mk ρ' κ' gs bs' ++ κ') [df] [fb'] ++ (mk ρ' κ' gs bs' ++ κ')) (lsink lr gbs.length))
    (hj : j < gbs.length) :
    LabR N (some (.fn ρ κ1 gs gbs j)) (some (.fn ρ' κ' gs bs' j)) := by
  simp only [LabR]
  intro m hm vs
  obtain ⟨_, _, _, hg⟩ := mvq_get hq
  obtain ⟨b', d, hb', hd, hw⟩ := hg j gbs[j] (List.getElem?_eq_getElem hj)
  simp only [callres, List.getElem?_eq_getElem hj, hb']
  by_cases hvl : vs.length = arity gs j
  · simp only [hvl, if_true]
    have hvr := hv.push' vs (hvl.trans (arity_of hd))
    by_cases hjq : j = q
    · rw [if_pos hjq] at hw
      obtain ⟨gb', rfl, hgb⟩ := hw
      rw [group_fn (single_nj hdf), ap_scope]
      exact RO.ap (ih m hm _ _ _ _ _ _ _ _ hgb hvr (hC m hm vs (hjq ▸ hvl)))
    · rw [if_neg hjq] at hw
      exact RO.ap (ih m hm _ _ _ _ _ _ _ _ hw hvr (hA m hm))
  · simp only [hvl, if_false]

theorem envs {vr lr ρ ρ' κ κ' df fb fb' gs gbs bs' q}
    (hq : mvq vr (ldrop lr gbs.length) (lsink lr gbs.length) df gs gbs bs' 0 = some (some (q, fb')))
    (hfb : mv (vfun vr df.arity (arity gs q)) (lfun lr gbs.length) fb fb' = true)
    (hgs : ∀ i, isJoin gs i = false) (hdf : df.join = false) (hv : VR ρ ρ' vr) :
    ∀ N, (∀ m < N, Sim m) → LR N κ κ' lr →
      LR N (mk ρ (mk ρ κ [df] [fb] ++ κ) gs gbs ++ (mk ρ κ [df] [fb] ++ κ)) (mk ρ' κ' gs bs' ++ κ') (ldrop lr gbs.length) ∧
      ∀ vs : List Nat, vs.length = arity gs q →
        LR N (mk ρ (mk ρ κ [df] [fb] ++ κ) gs gbs ++ (mk ρ κ [df] [fb] ++ κ)) (mk (vs ++ ρ') (mk ρ' κ' gs bs' ++ κ') [df] [fb'] ++ (mk ρ' κ' gs bs' ++ κ')) (lsink lr gbs.length) ∧ LR N (mk ρ κ [df] [fb] ++ κ) (mk (vs ++ ρ') (mk ρ' κ' gs bs' ++ κ') [df] [fb'] ++ (mk ρ' κ' gs bs' ++ κ')) (lfun lr gbs.length) := by
  intro N
  induction N using Nat.strongRecOn with
  | _ N IH =>
  intro ih hl
  have low := fun m (hm : m < N) => IH m hm (fun m' h' => ih m' (by omega)) (hl.mono (by omega))
  obtain ⟨l1, l2, hqlt, _⟩ := mvq_get hq
  have mem : ∀ j < gbs.length, LabR N (some (.fn ρ (mk ρ κ [df] [fb] ++ κ) gs gbs j)) (some (.fn ρ' κ' gs bs' j)) :=
    fun j hj => mem_lab hq hdf hv ih (fun m hm => (low m hm).1)
      (fun m hm vs hvs => ((low m hm).2 vs hvs).1) hj
  have flab : ∀ vs : List Nat, vs.length = arity gs q →
      LabR N (some (.fn ρ κ [df] [fb] 0)) (some (.fn (vs ++ ρ') (mk ρ' κ' gs bs' ++ κ') [df] [fb'] 0)) :=
    fun vs hvs => f_lab hfb hv hvs ih (fun m hm => ((low m hm).2 vs hvs).2)
  refine ⟨?_, fun vs hvs => ⟨?_, ?_⟩⟩
  · intro i i' h
    unfold ldrop at h
    by_cases hi : i < gbs.length
    · simp only [hi, if_true, Option.some.injEq] at h; subst h
      rw [mk_lt hi, mk_lt (by rw [l2]; exact hi)]
      simp only [hgs, Bool.false_eq_true, if_false]
      exact mem i hi
    · simp only [hi, if_false] at h
      by_cases he : i = gbs.length
      · simp [he] at h
      · simp only [he, if_false, Option.map_eq_some_iff] at h
        obtain ⟨a, ha, rfl⟩ := h
        rw [mk_ge (by omega), kappa1' (by omega), mk_ge (by rw [l2]; omega), l2,
          show a + gbs.length - gbs.length = a by omega]
        exact hl _ _ ha
  · intro i i' h
    unfold lsink at h
    by_cases hi : i < gbs.length
    · simp only [hi, if_true, Option.some.injEq] at h; subst h
      rw [mk_lt hi, mk_ge (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.add_sub_cancel]
      rw [mk_lt (by rw [l2]; exact hi)]
      simp only [hgs, Bool.false_eq_true, if_false]
      exact mem i hi
    · simp only [hi, if_false] at h
      by_cases he : i = gbs.length
      · simp only [he, if_true, Option.some.injEq] at h; subst h; subst he
        rw [mk_ge (Nat.le_refl _), Nat.sub_self, kappa1 hdf, kappa1 hdf]
        exact flab vs hvs
      · simp only [he, if_false, Option.map_eq_some_iff] at h
        obtain ⟨a, ha, rfl⟩ := h
        rw [mk_ge (by omega), kappa1' (by omega), mk_ge (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.add_sub_cancel]
        rw [mk_ge (by rw [l2]; omega), l2, show a + gbs.length - gbs.length = a by omega]
        exact hl _ _ ha
  · intro i i' h
    unfold lfun at h
    by_cases hi : i = 0
    · simp only [hi, if_true, Option.some.injEq] at h; subst h; subst hi
      rw [kappa1 hdf, kappa1 hdf]
      exact flab vs hvs
    · simp only [hi, if_false, Option.map_eq_some_iff] at h
      obtain ⟨a, ha, rfl⟩ := h
      rw [kappa1' (by omega), mk_ge (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.add_sub_cancel]
      rw [mk_ge (by rw [l2]; omega), l2, show a + gbs.length - gbs.length = a by omega]
      exact hl _ _ ha

theorem call_eq (m : Nat) (ρ : List Nat) (κ : List Lab) (f : Nat) (as : List Atom) :
    eval (m + 1) ρ κ (.call f as) =
      match gets ρ as, κ[f]? with
      | some vs, some l => callres m vs l
      | _, _ => some .err := by
  simp only [eval]
  rcases gets ρ as with _ | vs <;> rcases κ[f]? with _ | ⟨ρ', κ', ds, bs, i⟩ | _ <;> try rfl

theorem sim : ∀ (n : Nat) (e e' : Expr) (vr : Nat → Nat) (lr : Nat → Option Nat)
    (ρ ρ' : List Nat) (κ κ' : List Lab), mv vr lr e e' = true → VR ρ ρ' vr → LR n κ κ' lr →
    RO lr (eval n ρ κ e) (eval n ρ' κ' e')
  | n, .ret a, e', vr, lr, ρ, ρ', κ, κ', h, hv, hl => by
    cases e' with
    | ret a' =>
      simp only [mv, beq_iff_eq] at h; subst h
      simp only [eval, atom_ren hv]
      rcases a.get ρ <;> simp [RO]
    | _ => simp [mv] at h
  | n, .add a b e, e', vr, lr, ρ, ρ', κ, κ', h, hv, hl => by
    cases e' with
    | add a' b' e' =>
      simp only [mv, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, h⟩ := h
      simp only [eval, atom_ren hv]
      rcases a.get ρ with _ | x <;> rcases b.get ρ with _ | y <;> simp only [RO]
      exact sim n e e' _ lr _ _ κ κ' h (hv.push' [x + y] rfl) hl
    | _ => simp [mv] at h
  | n, .lets as e, e', vr, lr, ρ, ρ', κ, κ', h, hv, hl => by
    cases e' with
    | lets as' e' =>
      simp only [mv, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      simp only [eval, gets_ren hv]
      rcases hg : gets ρ as with _ | vs <;> simp only [RO]
      exact sim n e e' _ lr _ _ κ κ' h (hv.push' vs (gets_len hg)) hl
    | _ => simp [mv] at h
  | n, .bind e₁ e₂, e', vr, lr, ρ, ρ', κ, κ', h, hv, hl => by
    cases e' with
    | bind e₁' e₂' =>
      simp only [mv, Bool.and_eq_true] at h
      have H := sim n e₁ e₁' vr lr ρ ρ' κ κ' h.1 hv hl
      simp only [eval]
      rcases h1 : eval n ρ κ e₁ with _ | ⟨v | ⟨i, vs, k⟩ | _⟩ <;>
        rcases h1' : eval n ρ' κ' e₁' with _ | ⟨v' | ⟨i', vs', k'⟩ | _⟩ <;>
        rw [h1, h1'] at H <;> simp only [RO] at H <;> simp only [RO]
      · subst H; exact sim n e₂ e₂' _ lr _ _ κ κ' h.2 (hv.push' [v] rfl) hl
      · exact H
    | _ => simp [mv] at h
  | n, .case a z t, e', vr, lr, ρ, ρ', κ, κ', h, hv, hl => by
    cases e' with
    | case a' z' t' =>
      simp only [mv, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, hz⟩, ht⟩ := h
      simp only [eval, atom_ren hv]
      rcases a.get ρ with _ | _ | v
      · simp [RO]
      · exact sim n z z' vr lr ρ ρ' κ κ' hz hv hl
      · exact sim n t t' _ lr _ _ κ κ' ht (hv.push' [v] rfl) hl
    | _ => simp [mv] at h
  | n, .group ds bs e, e', vr, lr, ρ, ρ', κ, κ', h, hv, hl => by
    have ih : ∀ m < n, Sim m := fun m hm e e' vr lr ρ ρ' κ κ' h hv hl =>
      sim m e e' vr lr ρ ρ' κ κ' h hv hl
    cases e' with
    | group ds' bs' e' =>
      rw [mv.eq_def] at h
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨rfl, hm⟩, hb⟩ | h
      · obtain ⟨l1, l2, hg⟩ := mvs_get hm
        have H := sim n e e' vr (lup lr bs.length) ρ ρ' _ _ hb hv (grp_LR hm hv n ih hl)
        rcases h1 : eval n ρ (mk ρ κ ds bs ++ κ) e with _ | ⟨v | ⟨i, vs, k⟩ | _⟩ <;>
          rcases h1' : eval n ρ' (mk ρ' κ' ds bs' ++ κ') e' with _ | ⟨v' | ⟨i', vs', k'⟩ | _⟩ <;>
          rw [h1, h1'] at H <;> simp only [RO] at H
        · cases n <;> simp [eval, h1, h1', RO]
        · subst H; cases n <;> simp [eval, h1, h1', RO]
        · obtain ⟨hl', rfl, rfl⟩ := H
          unfold lup at hl'
          by_cases hi : i < bs.length
          · simp only [hi, if_true, Option.some.injEq] at hl'; subst hl'
            obtain ⟨b', d, hb', hd, hmb⟩ := hg i bs[i] (List.getElem?_eq_getElem hi)
            cases n with
            | zero =>
              simp only [eval, h1, h1', List.getElem?_eq_getElem hi, hb']
              split <;> simp [RO]
            | succ m =>
              simp only [eval, h1, h1', List.getElem?_eq_getElem hi, hb']
              split
              · split
                · rename_i hvl
                  refine ih (min k m) (by omega) _ _ vr lr ρ ρ' κ κ' ?_ hv (hl.mono (by omega))
                  rw [mv.eq_def]
                  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
                  refine Or.inl ⟨⟨by simp, hm⟩, ?_⟩
                  simp only [mv, Bool.and_eq_true, beq_iff_eq, ren_lits, List.length_map, true_and]
                  rw [hvl, arity_of hd]; exact hmb
                · simp [RO]
              · simp [RO]
          · simp only [hi, if_false, Option.map_eq_some_iff] at hl'
            obtain ⟨a, ha, rfl⟩ := hl'
            have n1 : bs[i]? = none := List.getElem?_eq_none (by omega)
            have n2 : bs'[a + bs.length]? = none := List.getElem?_eq_none (by omega)
            cases n <;>
              simp only [eval, h1, h1', n1, n2, RO, l2, show a + bs.length - bs.length = a by omega] <;>
              simp [ha]
        · cases n <;> simp [eval, h1, h1', RO]
      · split at h
        · rename_i df fb gs gbs ge
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
          obtain ⟨⟨⟨hdf, rfl⟩, hgs⟩, hrest⟩ := h
          split at hrest
          · rename_i q fb' hq
            simp only [Bool.and_eq_true] at hrest
            obtain ⟨hfb, hge⟩ := hrest
            have hgs' := nj_all hgs
            obtain ⟨_, l2, _, _⟩ := mvq_get hq
            have E := (envs hq hfb hgs' hdf hv n ih hl).1
            have H := sim n ge e' vr (ldrop lr gbs.length) ρ ρ' _ _ hge hv E
            rw [group_fn (single_nj hdf), group_fn hgs', group_fn hgs', l2]
            exact ro_drop H
          · simp at hrest
        · simp at h
    | _ => simp [mv] at h
  | n, .call f as, e', vr, lr, ρ, ρ', κ, κ', h, hv, hl => by
    cases e' with
    | call f' as' =>
      simp only [mv, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hf, rfl⟩ := h
      have L := hl f f' hf
      cases n with
      | zero =>
        simp only [eval, gets_ren hv]
        rcases gets ρ as with _ | vs <;> rcases hk : κ[f]? with _ | ⟨_⟩ | _ <;>
          rcases hk' : κ'[f']? with _ | ⟨_⟩ | _ <;> rw [hk, hk'] at L <;> simp_all [LabR, RO]
      | succ m =>
        rw [call_eq, call_eq, gets_ren hv]
        rcases gets ρ as with _ | vs
        · simp [RO]
        rcases hk : κ[f]? with _ | ⟨_⟩ | _ <;> rcases hk' : κ'[f']? with _ | ⟨_⟩ | _ <;>
          rw [hk, hk'] at L <;> simp only [LabR] at L <;>
          first
            | (dsimp only; rw [L m (by omega) vs]; exact RO.refl (callres_nj _ _ _))
            | simp [callres, RO]
    | _ => simp [mv] at h
  | n, .jump j as, e', vr, lr, ρ, ρ', κ, κ', h, hv, hl => by
    cases e' with
    | jump j' as' =>
      simp only [mv, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hj, rfl⟩ := h
      cases n <;> simp only [eval, gets_ren hv] <;> rcases gets ρ as <;> simp [RO, hj]
    | _ => simp [mv] at h
termination_by n e => (n, sizeOf e)

theorem move_sound {e e' : Expr} (h : move e e' = true) (n : Nat) : run n e = run n e' := by
  have hv : VR [] [] id := fun _ => rfl
  have hl : LR n [] [] some := fun i i' _ => by simp [LabR]
  exact RO.ap (sim n e e' id some [] [] [] [] h hv hl)

theorem pipe_sound {e e₁ e₂ : Expr} (h₁ : move e e₁ = true) (h₂ : check e₁ e₂ = true) (n : Nat) :
    run n e = run n e₂ :=
  (move_sound h₁ n).trans (check_sound h₂ n)

end Checkmate
