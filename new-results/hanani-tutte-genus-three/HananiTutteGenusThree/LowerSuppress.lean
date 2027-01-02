import HananiTutteGenusThree.LowerGood

/-!
# Suppressing internally disjoint chains of degree-two vertices

A chain with `n` edges has forward darts `fw c 0, …, fw c (n-1)` and backward darts
`bw c 0, …, bw c (n-1)`; the two darts of each edge are reversals of each other, and at every
interior vertex the two chain darts form a rotation cycle of length two. Contracting the first
`n - 1` edges of each chain, one after another, replaces the first forward dart `fw c 0` at the
starting vertex by the last forward dart `fw c (n-1)`, leaves all other rotations unchanged, and
isolates the contracted darts. Every contraction is a genuine rotation-minor step.
-/

namespace HananiTutteGenusThree.RotationMinor

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open Equiv Equiv.Perm

variable {D ι : Type} [Fintype D] [DecidableEq D] [DecidableEq ι]

/-- A family of dart chains indexed by `ι`. -/
structure Chains (D ι : Type) where
  len : ι → ℕ
  fw : ι → ℕ → D
  bw : ι → ℕ → D

namespace Chains

variable (C : Chains D ι)

/-- A dart at an interior vertex of some chain. -/
def Inner (x : D) : Prop :=
  ∃ c k, 0 < k ∧ k < C.len c ∧ (x = C.bw c (k - 1) ∨ x = C.fw c k)

/-- A dart of one of the first `m c` edges of some chain. -/
def Dead (m : ι → ℕ) (y : D) : Prop :=
  ∃ c i, i < m c ∧ (y = C.fw c i ∨ y = C.bw c i)

/-- The chain darts are pairwise distinct. -/
structure Distinct : Prop where
  fw_inj : ∀ c i c' j, i < C.len c → j < C.len c' → C.fw c i = C.fw c' j → c = c' ∧ i = j
  bw_inj : ∀ c i c' j, i < C.len c → j < C.len c' → C.bw c i = C.bw c' j → c = c' ∧ i = j
  fw_ne_bw : ∀ c i c' j, i < C.len c → j < C.len c' → C.fw c i ≠ C.bw c' j

/-- The hypotheses on the rotation state before suppression. -/
structure Fits (P : RotationState D) : Prop where
  pos : ∀ c, 0 < C.len c
  distinct : C.Distinct
  rev_fw : ∀ c i, i < C.len c → P.α (C.fw c i) = C.bw c i
  rev_bw : ∀ c i, i < C.len c → P.α (C.bw c i) = C.fw c i
  inner_bw : ∀ c k, 0 < k → k < C.len c → P.σ (C.bw c (k - 1)) = C.fw c k
  inner_fw : ∀ c k, 0 < k → k < C.len c → P.σ (C.fw c k) = C.bw c (k - 1)
  start : ∀ c, P.σ (C.fw c 0) ≠ C.fw c 0
  good : P.Good

/-- The current representative of a dart: the first forward dart of a chain is represented by
the forward dart of the first uncontracted edge. -/
noncomputable def rep (m : ι → ℕ) (x : D) : D := by
  classical
  exact if h : ∃ c, C.fw c 0 = x then C.fw h.choose (m h.choose) else x

variable {C}
variable {P : RotationState D}

theorem rep_start_of (hD : C.Distinct) (hpos : ∀ c, 0 < C.len c) (m : ι → ℕ) (c : ι) :
    C.rep m (C.fw c 0) = C.fw c (m c) := by
  classical
  have h : ∃ c', C.fw c' 0 = C.fw c 0 := ⟨c, rfl⟩
  unfold rep
  rw [dite_eq_left h]
  have hc := (hD.fw_inj _ _ _ _ (hpos _) (hpos c) h.choose_spec).1
  rw [hc]

theorem rep_start (hF : C.Fits P) (m : ι → ℕ) (c : ι) : C.rep m (C.fw c 0) = C.fw c (m c) :=
  rep_start_of hF.distinct hF.pos m c

theorem rep_other (m : ι → ℕ) {x : D} (hx : ∀ c, C.fw c 0 ≠ x) : C.rep m x = x := by
  classical
  unfold rep
  rw [dite_eq_right (by rintro ⟨c, hc⟩; exact hx c hc)]

theorem rep_update (hF : C.Fits P) (m : ι → ℕ) (c : ι) (n : ℕ) (x : D) :
    C.rep (Function.update m c n) x = if x = C.fw c 0 then C.fw c n else C.rep m x := by
  by_cases hx : ∃ c', C.fw c' 0 = x
  · obtain ⟨c', rfl⟩ := hx
    rw [rep_start hF, rep_start hF]
    by_cases hc : c' = c
    · subst hc
      simp
    · have hne : C.fw c' 0 ≠ C.fw c 0 := fun h =>
        hc (hF.distinct.fw_inj _ _ _ _ (hF.pos _) (hF.pos _) h).1
      rw [ite_eq_right hne, Function.update_of_ne hc]
  · have hx' : ∀ c', C.fw c' 0 ≠ x := fun c' h => hx ⟨c', h⟩
    rw [rep_other _ hx', rep_other _ hx', ite_eq_right (fun h => hx' c h.symm)]

/-- Outer darts are closed under the rotation. -/
theorem outer_closed (hF : C.Fits P) {x : D} (hx : ¬C.Inner x) : ¬C.Inner (P.σ x) := by
  rintro ⟨c, k, hk, hk', h | h⟩
  · apply hx
    refine ⟨c, k, hk, hk', .inr ?_⟩
    apply P.σ.injective
    rw [h, hF.inner_fw c k hk hk']
  · apply hx
    refine ⟨c, k, hk, hk', .inl ?_⟩
    apply P.σ.injective
    rw [h, hF.inner_bw c k hk hk']

/-- A representative of an outer dart is the dart itself or the current dart of a chain. -/
theorem rep_cases (hF : C.Fits P) (m : ι → ℕ) (x : D) :
    (C.rep m x = x ∧ ∀ c, C.fw c 0 ≠ x) ∨
      ∃ c, x = C.fw c 0 ∧ C.rep m x = C.fw c (m c) := by
  by_cases hx : ∃ c, C.fw c 0 = x
  · obtain ⟨c, rfl⟩ := hx
    exact .inr ⟨c, rfl, rep_start hF m c⟩
  · have hx' : ∀ c, C.fw c 0 ≠ x := fun c h => hx ⟨c, h⟩
    exact .inl ⟨rep_other m hx', hx'⟩

/-- Representatives are injective on outer darts while every chain is partly contracted. -/
theorem rep_inj (hF : C.Fits P) (m : ι → ℕ) (hm : ∀ c, m c < C.len c) {x y : D}
    (hx : ¬C.Inner x) (hy : ¬C.Inner y) (h : C.rep m x = C.rep m y) : x = y := by
  rcases rep_cases hF m x with ⟨h1, h2⟩ | ⟨c, rfl, h1⟩ <;>
    rcases rep_cases hF m y with ⟨h3, h4⟩ | ⟨c', rfl, h3⟩
  · rw [← h1, ← h3, h]
  · rw [h1, h3] at h
    subst h
    by_cases hz : m c' = 0
    · exact False.elim (h2 c' (by rw [hz]))
    · exact False.elim (hx ⟨c', m c', by omega, hm c', .inr rfl⟩)
  · rw [h1, h3] at h
    subst h
    by_cases hz : m c = 0
    · exact False.elim (h4 c (by rw [hz]))
    · exact False.elim (hy ⟨c, m c, by omega, hm c, .inr rfl⟩)
  · rw [h1, h3] at h
    have := (hF.distinct.fw_inj _ _ _ _ (hm c) (hm c') h).1
    rw [this]

/-- The invariant of a partially suppressed state; `m c` edges of chain `c` are contracted. -/
structure Inv (P : RotationState D) (m : ι → ℕ) (S : RotationState D) : Prop where
  bound : ∀ c, m c < C.len c
  outer : ∀ x, ¬C.Inner x → S.σ (C.rep m x) = C.rep m (P.σ x)
  inner_bw : ∀ c k, m c < k → k < C.len c → S.σ (C.bw c (k - 1)) = C.fw c k
  inner_fw : ∀ c k, m c < k → k < C.len c → S.σ (C.fw c k) = C.bw c (k - 1)
  dead_fw : ∀ c i, i < m c → S.σ (C.fw c i) = C.fw c i ∧ S.α (C.fw c i) = C.fw c i
  dead_bw : ∀ c i, i < m c → S.σ (C.bw c i) = C.bw c i ∧ S.α (C.bw c i) = C.bw c i
  rev : ∀ y, ¬C.Dead m y → S.α y = P.α y
  good : S.Good

theorem Inv.init (hF : C.Fits P) : C.Inv P (fun _ => 0) P := by
  have hrep : ∀ x, C.rep (fun _ => 0) x = x := by
    intro x
    rcases rep_cases hF (fun _ => 0) x with ⟨h, _⟩ | ⟨c, rfl, h⟩
    · exact h
    · exact h
  refine ⟨hF.pos, ?_, ?_, ?_, ?_, ?_, ?_, hF.good⟩
  · intro x _
    rw [hrep, hrep]
  · intro c k hk hk'
    exact hF.inner_bw c k hk hk'
  · intro c k hk hk'
    exact hF.inner_fw c k hk hk'
  · intro c i hi
    exact absurd hi (Nat.not_lt_zero _)
  · intro c i hi
    exact absurd hi (Nat.not_lt_zero _)
  · intro y _
    rfl

/-- One contraction step along a chain preserves the invariant. -/
theorem Inv.step (hF : C.Fits P) {m : ι → ℕ} {S : RotationState D} (hI : C.Inv P m S)
    (c : ι) (hc : m c + 1 < C.len c) :
    MinorStep S (S.contract (C.bw c (m c)) (C.fw c (m c))) ∧
    C.Inv P (Function.update m c (m c + 1)) (S.contract (C.bw c (m c)) (C.fw c (m c))) := by
  have hD := hF.distinct
  set a := C.bw c (m c) with ha_def
  set cc := C.fw c (m c) with hcc_def
  set bb := C.fw c (m c + 1) with hbb_def
  have hml : m c < C.len c := by omega
  have hσa : S.σ a = bb := by
    have h := hI.inner_bw c (m c + 1) (by omega) hc
    simpa using h
  have hσb : S.σ bb = a := by
    have h := hI.inner_fw c (m c + 1) (by omega) hc
    simpa using h
  have hnda : ¬C.Dead m a := by
    rintro ⟨c', i, hi, h | h⟩
    · exact hD.fw_ne_bw c' i c (m c) (by have := hI.bound c'; omega) hml h.symm
    · have := hD.bw_inj c (m c) c' i hml (by have := hI.bound c'; omega) h
      obtain ⟨rfl, rfl⟩ := this
      omega
  have hndc : ¬C.Dead m cc := by
    rintro ⟨c', i, hi, h | h⟩
    · have := hD.fw_inj c (m c) c' i hml (by have := hI.bound c'; omega) h
      obtain ⟨rfl, rfl⟩ := this
      omega
    · exact hD.fw_ne_bw c (m c) c' i hml (by have := hI.bound c'; omega) h
  have hαa : S.α a = cc := (hI.rev a hnda).trans (hF.rev_bw c (m c) hml)
  have hαc : S.α cc = a := (hI.rev cc hndc).trans (hF.rev_fw c (m c) hml)
  have hab : a ≠ bb := fun h => hD.fw_ne_bw c (m c + 1) c (m c) hc hml h.symm
  have hac : a ≠ cc := fun h => hD.fw_ne_bw c (m c) c (m c) hml hml h.symm
  have hbc : bb ≠ cc := fun h => by
    have := (hD.fw_inj c (m c + 1) c (m c) hc hml h).2
    omega
  have hpos : 0 < S.e := hI.good.pos_e (x := a) (by rw [hαa]; exact Ne.symm hac)
  have hdiff : ¬S.σ.SameCycle a cc := degreeTwo_other_cycle S.σ a bb cc hac hbc hσa hσb
  refine ⟨.contract S a cc hpos hac hdiff hαa hαc
    (fun h => hab (hσa.symm.trans h.1).symm), ?_⟩
  -- the new rotation
  have hnew : ∀ x, x ≠ a → x ≠ bb → x ≠ cc →
      (S.contract a cc).σ x = if S.σ x = cc then bb else S.σ x := fun x h1 h2 h3 =>
    suppress_degreeTwo_successor S.σ a bb cc hab hac hbc hσa hσb x h1 h2 h3
  have hnewb : (S.contract a cc).σ bb = if S.σ cc = cc then bb else S.σ cc :=
    suppress_degreeTwo_newdart S.σ a bb cc hab hac hbc hσa hσb
  have hfix : (S.contract a cc).σ a = a ∧ (S.contract a cc).σ cc = cc :=
    isolatePair_fixed _ a cc hac
  have hαfix : (S.contract a cc).α a = a ∧ (S.contract a cc).α cc = cc :=
    removeRev_fixed S.α a cc hαa hαc
  have hαaway : ∀ y, y ≠ a → y ≠ cc → (S.contract a cc).α y = S.α y := by
    intro y h1 h2
    change S.α (swap a cc y) = S.α y
    rw [swap_apply_of_ne_of_ne h1 h2]
  -- inner darts of chains are different from the three special darts
  have hinner_a : C.Inner a := ⟨c, m c + 1, by omega, hc, .inl (by simp [a])⟩
  have hinner_b : C.Inner bb := ⟨c, m c + 1, by omega, hc, .inr rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hI.good.contract hac hαa hαc⟩
  · intro c'
    by_cases h : c' = c
    · subst h
      simp only [Function.update_self]
      exact hc
    · rw [Function.update_of_ne h]
      exact hI.bound c'
  · intro x hx
    have hy := outer_closed hF hx
    rw [rep_update hF, rep_update hF]
    by_cases hxs : x = C.fw c 0
    · -- the first dart of the chain being contracted
      rw [ite_eq_left hxs]
      have hne : P.σ x ≠ x := by rw [hxs]; exact hF.start c
      have hy0 : P.σ x ≠ C.fw c 0 := by rw [← hxs]; exact hne
      rw [ite_eq_right hy0]
      have hS : S.σ cc = C.rep m (P.σ x) := by
        have h := hI.outer x hx
        rw [hxs, rep_start hF] at h
        rw [hxs]
        exact h
      have hSne : S.σ cc ≠ cc := by
        intro h
        rw [hS] at h
        have h' : C.rep m (P.σ x) = C.rep m x := by rw [h, hxs, rep_start hF]
        exact hne (rep_inj hF m hI.bound hy hx h')
      rw [hnewb, ite_eq_right hSne, hS]
    · rw [ite_eq_right hxs]
      -- the representative avoids the three special darts
      have hz : C.rep m x ≠ a ∧ C.rep m x ≠ bb ∧ C.rep m x ≠ cc := by
        rcases rep_cases hF m x with ⟨h1, h2⟩ | ⟨c', rfl, h1⟩
        · rw [h1]
          refine ⟨fun h => hx (h ▸ hinner_a), fun h => hx (h ▸ hinner_b), fun h => ?_⟩
          by_cases h0 : m c = 0
          · exact h2 c (by rw [h, hcc_def, h0])
          · exact hx ⟨c, m c, by omega, hml, .inr h⟩
        · have hcc' : c' ≠ c := fun h => hxs (by rw [h])
          rw [h1]
          refine ⟨fun h => hD.fw_ne_bw c' (m c') c (m c) (hI.bound c') hml h, fun h => ?_,
            fun h => ?_⟩
          · exact hcc' (hD.fw_inj _ _ _ _ (hI.bound c') hc h).1
          · exact hcc' (hD.fw_inj _ _ _ _ (hI.bound c') hml h).1
      rw [hnew _ hz.1 hz.2.1 hz.2.2, hI.outer x hx]
      by_cases hyc : C.rep m (P.σ x) = cc
      · rw [ite_eq_left hyc]
        have hy0 : P.σ x = C.fw c 0 := by
          apply rep_inj hF m hI.bound hy (fun h => ?_)
          · rw [hyc, rep_start hF]
          · rcases h with ⟨c', k, hk, hk', h | h⟩
            · exact hD.fw_ne_bw c 0 c' (k - 1) (hF.pos c) (by omega) h
            · have := hD.fw_inj c 0 c' k (hF.pos c) hk' h
              omega
        rw [ite_eq_left hy0]
      · rw [ite_eq_right hyc]
        have hy0 : P.σ x ≠ C.fw c 0 := by
          intro h
          apply hyc
          rw [h, rep_start hF]
        rw [ite_eq_right hy0]
  · intro c' k hk hk'
    have hmk : m c' < k := by
      by_cases h : c' = c
      · subst h
        simp only [Function.update_self] at hk
        omega
      · rwa [Function.update_of_ne h] at hk
    have hu1 : C.bw c' (k - 1) ≠ a := by
      intro h
      have := hD.bw_inj c' (k - 1) c (m c) (by omega) hml h
      obtain ⟨rfl, h2⟩ := this
      simp only [Function.update_self] at hk
      omega
    have hu2 : C.bw c' (k - 1) ≠ bb := fun h =>
      hD.fw_ne_bw c (m c + 1) c' (k - 1) hc (by omega) h.symm
    have hu3 : C.bw c' (k - 1) ≠ cc := fun h =>
      hD.fw_ne_bw c (m c) c' (k - 1) hml (by omega) h.symm
    rw [hnew _ hu1 hu2 hu3, hI.inner_bw c' k hmk hk']
    have hne : C.fw c' k ≠ cc := by
      intro h
      have := hD.fw_inj c' k c (m c) hk' hml h
      obtain ⟨rfl, h2⟩ := this
      simp only [Function.update_self] at hk
      omega
    rw [ite_eq_right hne]
  · intro c' k hk hk'
    have hmk : m c' < k := by
      by_cases h : c' = c
      · subst h
        simp only [Function.update_self] at hk
        omega
      · rwa [Function.update_of_ne h] at hk
    have hu1 : C.fw c' k ≠ a := fun h => hD.fw_ne_bw c' k c (m c) hk' hml h
    have hu2 : C.fw c' k ≠ bb := by
      intro h
      have := hD.fw_inj c' k c (m c + 1) hk' hc h
      obtain ⟨rfl, h2⟩ := this
      simp only [Function.update_self] at hk
      omega
    have hu3 : C.fw c' k ≠ cc := by
      intro h
      have := hD.fw_inj c' k c (m c) hk' hml h
      obtain ⟨rfl, h2⟩ := this
      simp only [Function.update_self] at hk
      omega
    rw [hnew _ hu1 hu2 hu3, hI.inner_fw c' k hmk hk']
    rw [ite_eq_right (fun h => hD.fw_ne_bw c (m c) c' (k - 1) hml (by omega) h.symm)]
  · intro c' i hi
    by_cases hnew' : c' = c ∧ i = m c
    · obtain ⟨rfl, rfl⟩ := hnew'
      exact ⟨hfix.2, hαfix.2⟩
    · have hi' : i < m c' := by
        by_cases h : c' = c
        · subst h
          simp only [Function.update_self] at hi
          have : i ≠ m c' := fun h' => hnew' ⟨rfl, h'⟩
          omega
        · rwa [Function.update_of_ne h] at hi
      have hl : i < C.len c' := by have := hI.bound c'; omega
      have hu1 : C.fw c' i ≠ a := fun h => hD.fw_ne_bw c' i c (m c) hl hml h
      have hu2 : C.fw c' i ≠ bb := by
        intro h
        have := hD.fw_inj c' i c (m c + 1) hl hc h
        obtain ⟨rfl, h2⟩ := this
        omega
      have hu3 : C.fw c' i ≠ cc := by
        intro h
        have := hD.fw_inj c' i c (m c) hl hml h
        obtain ⟨rfl, h2⟩ := this
        omega
      obtain ⟨h1, h2⟩ := hI.dead_fw c' i hi'
      refine ⟨?_, ?_⟩
      · rw [hnew _ hu1 hu2 hu3, h1, ite_eq_right hu3]
      · rw [hαaway _ hu1 hu3, h2]
  · intro c' i hi
    by_cases hnew' : c' = c ∧ i = m c
    · obtain ⟨rfl, rfl⟩ := hnew'
      exact ⟨hfix.1, hαfix.1⟩
    · have hi' : i < m c' := by
        by_cases h : c' = c
        · subst h
          simp only [Function.update_self] at hi
          have : i ≠ m c' := fun h' => hnew' ⟨rfl, h'⟩
          omega
        · rwa [Function.update_of_ne h] at hi
      have hl : i < C.len c' := by have := hI.bound c'; omega
      have hu1 : C.bw c' i ≠ a := by
        intro h
        have := hD.bw_inj c' i c (m c) hl hml h
        obtain ⟨rfl, h2⟩ := this
        omega
      have hu2 : C.bw c' i ≠ bb := fun h => hD.fw_ne_bw c (m c + 1) c' i hc hl h.symm
      have hu3 : C.bw c' i ≠ cc := fun h => hD.fw_ne_bw c (m c) c' i hml hl h.symm
      obtain ⟨h1, h2⟩ := hI.dead_bw c' i hi'
      refine ⟨?_, ?_⟩
      · rw [hnew _ hu1 hu2 hu3, h1, ite_eq_right hu3]
      · rw [hαaway _ hu1 hu3, h2]
  · intro y hy
    have hya : y ≠ a := fun h => hy ⟨c, m c, by simp, .inr h⟩
    have hyc : y ≠ cc := fun h => hy ⟨c, m c, by simp, .inl h⟩
    have hy' : ¬C.Dead m y := by
      rintro ⟨c', i, hi, h⟩
      apply hy
      refine ⟨c', i, ?_, h⟩
      by_cases hc' : c' = c
      · subst hc'
        simp only [Function.update_self]
        omega
      · rwa [Function.update_of_ne hc']
    rw [hαaway y hya hyc, hI.rev y hy']

/-- The list of contractions of `n` consecutive edges of chain `c`, starting at edge `s`. -/
def chainSteps (C : Chains D ι) (c : ι) : ℕ → ℕ → List (D × D)
  | _, 0 => []
  | s, n + 1 => (C.bw c s, C.fw c s) :: chainSteps C c (s + 1) n

/-- Contract a list of edges, one after another. -/
def contractMany : RotationState D → List (D × D) → RotationState D
  | P, [] => P
  | P, e :: L => contractMany (P.contract e.1 e.2) L

theorem contractMany_append (P : RotationState D) (L M : List (D × D)) :
    contractMany P (L ++ M) = contractMany (contractMany P L) M := by
  induction L generalizing P with
  | nil => rfl
  | cons e L ih => exact ih _

theorem Inv.chain (hF : C.Fits P) (c : ι) :
    ∀ (n : ℕ) (m : ι → ℕ) (S : RotationState D), C.Inv P m S → m c + n < C.len c →
      Relation.ReflTransGen MinorStep S (contractMany S (C.chainSteps c (m c) n)) ∧
      C.Inv P (Function.update m c (m c + n)) (contractMany S (C.chainSteps c (m c) n)) := by
  intro n
  induction n with
  | zero =>
    intro m S hI _
    refine ⟨.refl, ?_⟩
    change C.Inv P (Function.update m c (m c + 0)) S
    rw [Nat.add_zero, Function.update_eq_self]
    exact hI
  | succ n ih =>
    intro m S hI hn
    obtain ⟨hstep, hI'⟩ := hI.step hF c (by omega)
    have h := ih _ _ hI' (by simp only [Function.update_self]; omega)
    simp only [Function.update_self, Function.update_idem] at h
    refine ⟨(Relation.ReflTransGen.single hstep).trans h.1, ?_⟩
    have he : m c + 1 + n = m c + (n + 1) := by omega
    rw [he] at h
    exact h.2

/-- All contractions, chain after chain. -/
def allSteps (C : Chains D ι) (cs : List ι) : List (D × D) :=
  cs.flatMap fun c => C.chainSteps c 0 (C.len c - 1)

theorem Inv.all (hF : C.Fits P) :
    ∀ (cs : List ι) (m : ι → ℕ) (S : RotationState D), cs.Nodup →
      (∀ c ∈ cs, m c = 0) →
      C.Inv P m S →
      Relation.ReflTransGen MinorStep S (contractMany S (C.allSteps cs)) ∧
      C.Inv P (fun c => if c ∈ cs then C.len c - 1 else m c)
        (contractMany S (C.allSteps cs)) := by
  intro cs
  induction cs with
  | nil =>
    intro m S _ _ hI
    refine ⟨.refl, ?_⟩
    simpa [allSteps, contractMany] using hI
  | cons c cs ih =>
    intro m S hnd hz hI
    obtain ⟨hnotin, hnd'⟩ := List.nodup_cons.1 hnd
    have hm0 : m c = 0 := hz c List.mem_cons_self
    obtain ⟨h1, hI1⟩ := Chains.Inv.chain hF c (C.len c - 1) m S hI
      (by have := hF.pos c; omega)
    rw [hm0] at h1 hI1
    have hz' : ∀ c' ∈ cs, Function.update m c (0 + (C.len c - 1)) c' = 0 := by
      intro c' hc'
      have hne : c' ≠ c := fun h => hnotin (h ▸ hc')
      rw [Function.update_of_ne hne]
      exact hz c' (List.mem_cons_of_mem _ hc')
    obtain ⟨h2, hI2⟩ := ih _ _ hnd' hz' hI1
    have hsteps : C.allSteps (c :: cs) = C.chainSteps c 0 (C.len c - 1) ++ C.allSteps cs := by
      simp [allSteps]
    rw [hsteps, contractMany_append]
    refine ⟨h1.trans h2, ?_⟩
    have hfun : (fun c' => if c' ∈ cs then C.len c' - 1 else
        Function.update m c (0 + (C.len c - 1)) c') =
        (fun c' => if c' ∈ c :: cs then C.len c' - 1 else m c') := by
      funext c'
      by_cases h : c' = c
      · subst h
        simp [hnotin]
      · by_cases h' : c' ∈ cs
        · simp [h', h]
        · simp [h', h, Function.update_of_ne h]
    rw [← hfun]
    exact hI2

end Chains

variable [Fintype ι]

/-- **Chain suppression.** If the chain darts fit the rotation state, then contracting all but
the last edge of every chain is a rotation-minor sequence. In the result, the rotation on outer
darts is the old rotation with the first forward dart of each chain replaced by its last forward
dart; the contracted darts are isolated and the reversal is otherwise unchanged. -/
theorem Chains.suppress (C : Chains D ι) {P : RotationState D} (hF : C.Fits P) :
    ∃ S : RotationState D, Relation.ReflTransGen MinorStep P S ∧
      (∀ x, ¬C.Inner x →
        S.σ (C.rep (fun c => C.len c - 1) x) = C.rep (fun c => C.len c - 1) (P.σ x)) ∧
      (∀ c i, i < C.len c - 1 → S.σ (C.fw c i) = C.fw c i ∧ S.α (C.fw c i) = C.fw c i ∧
        S.σ (C.bw c i) = C.bw c i ∧ S.α (C.bw c i) = C.bw c i) ∧
      (∀ y, ¬C.Dead (fun c => C.len c - 1) y → S.α y = P.α y) ∧ S.Good := by
  classical
  let cs := (Finset.univ : Finset ι).toList
  obtain ⟨h1, hI⟩ := Chains.Inv.all hF cs (fun _ => 0) P (Finset.nodup_toList _)
    (fun _ _ => rfl) (Chains.Inv.init hF)
  have hfun : (fun c => if c ∈ cs then C.len c - 1 else 0) = fun c => C.len c - 1 := by
    funext c
    simp [cs]
  rw [hfun] at hI
  refine ⟨_, h1, hI.outer, ?_, hI.rev, hI.good⟩
  intro c i hi
  exact ⟨(hI.dead_fw c i hi).1, (hI.dead_fw c i hi).2, (hI.dead_bw c i hi).1,
    (hI.dead_bw c i hi).2⟩

end HananiTutteGenusThree.RotationMinor
