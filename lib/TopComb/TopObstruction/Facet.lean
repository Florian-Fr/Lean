module

public import TopComb.TopObstruction.Homogeneous

@[expose] public section

/-!
# The facet identity

For an affinely independent simplex `Y` in `V` with `0` not on its boundary, and a direction
`w ≠ 0` whose ray misses the faces of codimension two,
`[0 ∈ int Y] · sign (hdet b Y) = ∑ⱼ (-1)ʲ · (-[ℝ_{>0} w meets facet j] · sign (rdet b w facetⱼ))`
(`facet_identity`): the ray from `0` leaves the simplex once if `0` is inside, and enters and
leaves it (or misses it) otherwise. This is step 5 of the proof of Özaydin's theorem in
arXiv:1605.05141, §3.2, with the conventions of `TopObstruction.Defs`.

In barycentric coordinates `α` of `0` and `β` of `w` (`∑ αᵢ = 1`, `∑ βᵢ = 0`), the ray is
`t ↦ α + t β`, and it crosses the facet opposite to `j` at `t = -αⱼ/βⱼ`, entering if `βⱼ > 0`
and leaving if `βⱼ < 0` (`IsHit`, `sum_isHit`).
-/

noncomputable section

open Finset

namespace TopComb.TopObstruction

/-- The ray `t ↦ α + t β` crosses the facet opposite to `j` at a positive time, transversally,
at a point where all other coordinates are positive. -/
def IsHit {k : ℕ} (α β : Fin k → ℝ) (j : Fin k) : Prop :=
  β j ≠ 0 ∧ 0 < -α j / β j ∧ ∀ i, i ≠ j → 0 < α i + (-α j / β j) * β i

open scoped Classical in
/-- **Counting crossings.** The signed number of crossings of the ray `t ↦ α + t β`, `t > 0`,
with the facets of the simplex is `-1` if the ray starts inside and `0` otherwise. -/
theorem sum_isHit {k : ℕ} (α β : Fin k → ℝ) (hβ : ∑ i, β i = 0) (hβ0 : ∃ i, β i ≠ 0)
    (h1 : (∀ i, 0 ≤ α i) → ∀ i, 0 < α i)
    (h2 : ∀ t : ℝ, 0 < t → (∀ i, 0 ≤ α i + t * β i) → ∀ i j, i ≠ j →
      α i + t * β i = 0 → α j + t * β j ≠ 0) :
    ∑ j, (if IsHit α β j then (SignType.sign (β j) : ℤ) else 0) =
      -(if ∀ i, 0 < α i then 1 else 0) := by
  classical
  set T : Fin k → ℝ := fun i => -α i / β i with hT
  have hpos : ∀ i t, 0 < β i → (0 < α i + t * β i ↔ T i < t) := by
    intro i t hb
    simp only [hT]
    rw [div_lt_iff₀ hb]
    constructor <;> intro h <;> linarith
  have hposle : ∀ i t, 0 < β i → (0 ≤ α i + t * β i ↔ T i ≤ t) := by
    intro i t hb
    simp only [hT]
    rw [div_le_iff₀ hb]
    constructor <;> intro h <;> linarith
  have hneg : ∀ i t, β i < 0 → (0 < α i + t * β i ↔ t < T i) := by
    intro i t hb
    simp only [hT]
    rw [lt_div_iff_of_neg hb]
    constructor <;> intro h <;> linarith
  have hnegle : ∀ i t, β i < 0 → (0 ≤ α i + t * β i ↔ t ≤ T i) := by
    intro i t hb
    simp only [hT]
    rw [le_div_iff_of_neg hb]
    constructor <;> intro h <;> linarith
  have hzero : ∀ i, β i ≠ 0 → α i + T i * β i = 0 := by
    intro i hb
    simp only [hT]
    field_simp
    ring
  obtain ⟨jn, hjn⟩ : ∃ i, β i < 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨i, hi⟩ := hβ0
    have hlt : 0 < ∑ j, β j :=
      Finset.sum_pos' (fun j _ => hcon j) ⟨i, mem_univ _, lt_of_le_of_ne (hcon i) (Ne.symm hi)⟩
    linarith
  obtain ⟨jm, hjmJ, hjm⟩ :=
    Finset.exists_min_image (univ.filter fun i => β i < 0) T ⟨jn, by simp [hjn]⟩
  simp only [mem_filter, mem_univ, true_and] at hjmJ hjm
  let P : Prop := (∀ i, β i = 0 → 0 < α i) ∧ (∀ i, 0 < β i → T i < T jm) ∧ 0 < T jm
  -- a hit with `β j < 0` is at `jm`
  have C1 : ∀ j, IsHit α β j → β j < 0 → P ∧ j = jm := by
    rintro j ⟨hb, ht, hi⟩ hneg'
    have hjeq : j = jm := by
      by_contra hne
      have h3 := (hneg jm (T j) hjmJ).1 (hi jm (Ne.symm hne))
      have h4 := hjm j hneg'
      linarith
    subst hjeq
    refine ⟨⟨fun i hi0 => ?_, fun i hip => ?_, ht⟩, rfl⟩
    · have hij : i ≠ j := fun h => by rw [h] at hi0; exact hb hi0
      have h5 := hi i hij
      rwa [hi0, mul_zero, add_zero] at h5
    · have hij : i ≠ j := fun h => by rw [h] at hip; linarith
      exact (hpos i (T j) hip).1 (hi i hij)
  have hall_of : ∀ t, P → (∀ l, 0 < β l → T l ≤ t) → (∀ l, β l < 0 → t ≤ T l) →
      ∀ l, 0 ≤ α l + t * β l := by
    intro t hP hp hn l
    rcases lt_trichotomy (β l) 0 with hl | hl | hl
    · exact (hnegle l _ hl).2 (hn l hl)
    · rw [hl, mul_zero, add_zero]
      exact (hP.1 l hl).le
    · exact (hposle l _ hl).2 (hp l hl)
  -- if `P`, then `jm` is a hit
  have C2 : P → IsHit α β jm := by
    intro hP
    refine ⟨hjmJ.ne, hP.2.2, fun i hi => ?_⟩
    rcases lt_trichotomy (β i) 0 with hb | hb | hb
    · rcases (hjm i hb).lt_or_eq with hlt | heq
      · exact (hneg i _ hb).2 hlt
      · exfalso
        exact h2 (T jm) hP.2.2 (hall_of _ hP (fun l hl => (hP.2.1 l hl).le) hjm) i jm hi
          (by rw [heq]; exact hzero i hb.ne) (hzero jm hjmJ.ne)
    · rw [hb, mul_zero, add_zero]
      exact hP.1 i hb
    · exact (hpos i _ hb).2 (hP.2.1 i hb)
  -- a hit with `β j > 0`
  have C3 : ∀ j, IsHit α β j → 0 < β j →
      P ∧ 0 < T j ∧ ∀ i, 0 < β i → i ≠ j → T i < T j := by
    rintro j ⟨hb, ht, hi⟩ hp'
    have hlt : T j < T jm :=
      (hneg jm (T j) hjmJ).1 (hi jm fun h => by rw [h] at hjmJ; linarith)
    refine ⟨⟨fun i hi0 => ?_, fun i hip => ?_, by linarith⟩, ht,
      fun i hip hij => (hpos i _ hip).1 (hi i hij)⟩
    · have hij : i ≠ j := fun h => by rw [h] at hi0; exact hb hi0
      have h5 := hi i hij
      rwa [hi0, mul_zero, add_zero] at h5
    · rcases eq_or_ne i j with rfl | hij
      · exact hlt
      · exact lt_trans ((hpos i _ hip).1 (hi i hij)) hlt
  have hα0 : ∀ i, α i = α i + 0 * β i := fun i => by ring
  have C4 : (∀ i, 0 < α i) ↔ P ∧ ∀ i, 0 < β i → T i < 0 := by
    constructor
    · intro ha
      have hjm0 : 0 < T jm := (hneg jm 0 hjmJ).1 (by rw [← hα0]; exact ha jm)
      have hp0 : ∀ i, 0 < β i → T i < 0 := fun i hip =>
        (hpos i 0 hip).1 (by rw [← hα0]; exact ha i)
      exact ⟨⟨fun i _ => ha i, fun i hip => (hp0 i hip).trans hjm0, hjm0⟩, hp0⟩
    · rintro ⟨⟨h0, _, ht⟩, hp0⟩ i
      rcases lt_trichotomy (β i) 0 with hb | hb | hb
      · rw [hα0 i]
        exact (hneg i 0 hb).2 (ht.trans_le (hjm i hb))
      · exact h0 i hb
      · rw [hα0 i]
        exact (hpos i 0 hb).2 (hp0 i hb)
  by_cases hPP : P
  · have hhit : IsHit α β jm := C2 hPP
    by_cases hM : ∃ i, 0 < β i ∧ 0 < T i
    · obtain ⟨i0, hi0b, hi0t⟩ := hM
      obtain ⟨jp, hjpJ, hjp⟩ :=
        Finset.exists_max_image (univ.filter fun i => 0 < β i) T ⟨i0, by simp [hi0b]⟩
      simp only [mem_filter, mem_univ, true_and] at hjpJ hjp
      have hjpt : 0 < T jp := lt_of_lt_of_le hi0t (hjp i0 hi0b)
      have hjphit : IsHit α β jp := by
        refine ⟨hjpJ.ne', hjpt, fun i hi => ?_⟩
        rcases lt_trichotomy (β i) 0 with hb | hb | hb
        · exact (hneg i _ hb).2 ((hPP.2.1 jp hjpJ).trans_le (hjm i hb))
        · rw [hb, mul_zero, add_zero]
          exact hPP.1 i hb
        · rcases (hjp i hb).lt_or_eq with hlt | heq
          · exact (hpos i _ hb).2 hlt
          · exfalso
            exact h2 (T jp) hjpt (hall_of _ hPP hjp fun l hl =>
                ((hPP.2.1 jp hjpJ).trans_le (hjm l hl)).le) i jp hi
              (by rw [← heq]; exact hzero i hb.ne') (hzero jp hjpJ.ne')
      have hne : jp ≠ jm := fun h => by rw [h] at hjpJ; linarith
      have hnotin : ¬ ∀ i, 0 < α i := fun h => by
        have := (C4.1 h).2 jp hjpJ
        linarith
      rw [Fintype.sum_eq_add jp jm hne, ite_eq_left hjphit, ite_eq_left hhit, ite_eq_right hnotin,
        sign_pos hjpJ, sign_neg hjmJ]
      · simp
      · rintro x ⟨hx1, hx2⟩
        rw [ite_eq_right]
        intro hx
        rcases lt_trichotomy (β x) 0 with hb | hb | hb
        · exact hx2 (C1 x hx hb).2
        · exact hx.1 hb
        · obtain ⟨_, _, hlt⟩ := C3 x hx hb
          have h6 := hlt jp hjpJ (Ne.symm hx1)
          have h7 := hjp x hb
          linarith
    · push Not at hM
      have hin : ∀ i, 0 < α i := by
        rw [C4]
        refine ⟨hPP, fun i hi => lt_of_le_of_ne (hM i hi) fun h0' => ?_⟩
        have hai : α i = 0 := by
          have h8 := hzero i hi.ne'
          rwa [h0', zero_mul, add_zero] at h8
        have hall : ∀ l, 0 ≤ α l := by
          intro l
          have h9 := hall_of 0 hPP hM fun l hl => hPP.2.2.le.trans (hjm l hl)
          have h10 := h9 l
          linarith
        exact (h1 hall i).ne' hai
      rw [Fintype.sum_eq_single jm, ite_eq_left hhit, sign_neg hjmJ, ite_eq_left hin]
      · simp
      · intro x hx
        rw [ite_eq_right]
        intro hx'
        rcases lt_trichotomy (β x) 0 with hb | hb | hb
        · exact hx (C1 x hx' hb).2
        · exact hx'.1 hb
        · obtain ⟨_, ht, _⟩ := C3 x hx' hb
          linarith [hM x hb]
  · have hnotin : ¬ ∀ i, 0 < α i := fun h => hPP (C4.1 h).1
    rw [Finset.sum_eq_zero, ite_eq_right hnotin]
    · simp
    · intro x _
      rw [ite_eq_right]
      intro hx
      rcases lt_trichotomy (β x) 0 with hb | hb | hb
      · exact hPP (C1 x hx hb).1
      · exact hx.1 hb
      · exact hPP (C3 x hx hb).1

theorem sign_neg_one_pow_mul (j : ℕ) (x : ℝ) :
    (SignType.sign ((-1) ^ j * x) : ℤ) = (-1) ^ j * (SignType.sign x : ℤ) := by
  rcases Nat.even_or_odd j with h | h
  · simp [h.neg_one_pow]
  · simp [h.neg_one_pow, Left.sign_neg]

section Geometric

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}
  (b : Module.Basis (Fin (m + 1)) ℝ V)

open scoped Classical in
/-- **The facet identity.** For an affinely independent simplex `Y` whose boundary misses `0`
and a direction `w ≠ 0` whose ray misses the faces of codimension two of `Y`, the orientation
term `[0 ∈ int Y] · sign (hdet b Y)` is the coboundary of the ray terms of the facets. -/
theorem facet_identity (Y : Fin (m + 2) → V) (hY : hdet b Y ≠ 0) {w : V} (hw : w ≠ 0)
    (h1 : ∀ α : Fin (m + 2) → ℝ, (∀ i, 0 ≤ α i) → ∑ i, α i = 1 → ∑ i, α i • Y i = 0 →
      ∀ i, 0 < α i)
    (h2 : ∀ t : ℝ, 0 < t → ∀ α : Fin (m + 2) → ℝ, (∀ i, 0 ≤ α i) → ∑ i, α i = 1 →
      ∑ i, α i • Y i = t • w → ∀ i j, i ≠ j → α i = 0 → α j ≠ 0) :
    (if Inside Y then (SignType.sign (hdet b Y) : ℤ) else 0) =
      ∑ j : Fin (m + 2), (-1) ^ (j : ℕ) *
        (if RayHits w (fun i => Y (j.succAbove i)) then
          -(SignType.sign (rdet b w fun i => Y (j.succAbove i)) : ℤ) else 0) := by
  obtain ⟨α, hα, hαu⟩ := existsUnique_hcoord_comb b hY (hcoord b 0)
  obtain ⟨β, hβ, -⟩ := existsUnique_hcoord_comb b hY (vcoord b w)
  have decode : ∀ (γ : Fin (m + 2) → ℝ) (s : ℝ) (P : V),
      ∑ i, γ i • hcoord b (Y i) = Matrix.vecCons s (fun j => b.repr P j) →
        ∑ i, γ i = s ∧ ∑ i, γ i • Y i = P := by
    intro γ s P h
    rw [sum_smul_hcoord] at h
    refine ⟨by simpa using congrFun h 0, ?_⟩
    apply b.ext_elem
    intro j
    simpa using congrFun h j.succ
  obtain ⟨hα1, hαY⟩ := decode α 1 0 hα
  obtain ⟨hβ0, hβY⟩ := decode β 0 w hβ
  have hInside : Inside Y ↔ ∀ i, 0 < α i := by
    constructor
    · rintro ⟨α', hpos, hs, hsY⟩
      have h' : α' = α := hαu α' (hcoord_eq_sum b hs hsY).symm
      rw [← h']
      exact hpos
    · intro hpos
      exact ⟨α, hpos, hα1, hαY⟩
  have hcomb : ∀ t : ℝ, ∑ i, (α i + t * β i) • Y i = t • w ∧ ∑ i, (α i + t * β i) = 1 := by
    intro t
    constructor
    · simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hαY, hβY,
        zero_add]
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hα1, hβ0, mul_zero, add_zero]
  have hHit : ∀ j, β j ≠ 0 → (RayHits w (fun i => Y (j.succAbove i)) ↔ IsHit α β j) := by
    intro j hbj
    constructor
    · rintro ⟨t, ht, μ, hμ, hμ1, hμY⟩
      let α' : Fin (m + 2) → ℝ := j.insertNth 0 μ
      have hs : ∑ i, α' i = 1 := by
        rw [Fin.sum_univ_succAbove _ j]
        simp [α', hμ1]
      have hsY : ∑ i, α' i • Y i = t • w := by
        rw [Fin.sum_univ_succAbove _ j]
        simp [α', hμY]
      have hu : α' = fun i => α i + t * β i :=
        (existsUnique_hcoord_comb b hY (hcoord b (t • w))).unique
          (hcoord_eq_sum b hs hsY).symm (hcoord_eq_sum b (hcomb t).2 (hcomb t).1).symm
      have hj : α j + t * β j = 0 := by
        have h' := congrFun hu j
        simp only [α', Fin.insertNth_apply_same] at h'
        exact h'.symm
      have htj : t = -α j / β j := by
        rw [eq_div_iff hbj]
        linarith
      refine ⟨hbj, htj ▸ ht, fun i hi => ?_⟩
      obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi
      have h' := congrFun hu (j.succAbove i')
      simp only [α', Fin.insertNth_apply_succAbove] at h'
      rw [← htj, ← h']
      exact hμ i'
    · rintro ⟨_, ht, hi⟩
      set t := -α j / β j with htdef
      have hj : α j + t * β j = 0 := by
        rw [htdef]
        field_simp
        ring
      refine ⟨t, ht, fun i => α (j.succAbove i) + t * β (j.succAbove i),
        fun i => hi _ (Fin.succAbove_ne j i), ?_, ?_⟩
      · have h' := (hcomb t).2
        rw [Fin.sum_univ_succAbove _ j, hj, zero_add] at h'
        exact h'
      · have h' := (hcomb t).1
        rw [Fin.sum_univ_succAbove _ j, hj, zero_smul, zero_add] at h'
        exact h'
  have hterm : ∀ j : Fin (m + 2), (-1) ^ (j : ℕ) *
      (if RayHits w (fun i => Y (j.succAbove i)) then
        -(SignType.sign (rdet b w fun i => Y (j.succAbove i)) : ℤ) else 0) =
      -(SignType.sign (hdet b Y) : ℤ) *
        (if IsHit α β j then (SignType.sign (β j) : ℤ) else 0) := by
    intro j
    rw [rdet_facet b Y hβ0 hβY j]
    by_cases hbj : β j = 0
    · have hnh : ¬ IsHit α β j := fun h => h.1 hbj
      simp [hbj, hnh]
    · by_cases hh : IsHit α β j
      · rw [ite_eq_left ((hHit j hbj).2 hh), ite_eq_left hh, mul_assoc,
          sign_neg_one_pow_mul, sign_mul, SignType.coe_mul]
        have hsq : ((-1 : ℤ) ^ (j : ℕ)) * (-1) ^ (j : ℕ) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]
          simp
        linear_combination (-(SignType.sign (β j) : ℤ) * (SignType.sign (hdet b Y) : ℤ)) * hsq
      · rw [ite_eq_right (fun h => hh ((hHit j hbj).1 h)), ite_eq_right hh]
        simp
  have hβne : ∃ i, β i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hw
    rw [← hβY]
    simp [hcon]
  have hsum := sum_isHit α β hβ0 hβne (fun hnn => h1 α hnn hα1 hαY)
    (fun t ht hnn i j hij hi hj =>
      h2 t ht (fun i => α i + t * β i) hnn (hcomb t).2 (hcomb t).1 i j hij hi hj)
  rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.mul_sum, hsum]
  by_cases hin : ∀ i, 0 < α i
  · rw [ite_eq_left (hInside.2 hin), ite_eq_left hin]
    ring
  · rw [ite_eq_right (fun h => hin (hInside.1 h)), ite_eq_right hin]
    ring

end Geometric

end TopComb.TopObstruction
