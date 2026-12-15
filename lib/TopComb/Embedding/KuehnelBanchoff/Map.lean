module

public import TopComb.Embedding.KuehnelBanchoff.SolidTorus
public import TauCeti.Topology.ComplexProjectiveSpace.Projectivization

@[expose] public section

/-!
# A continuous map `|Σ_{ℂP²}| → ℂP²` after Kühnel and Banchoff

A continuous map `|Σ_{ℂP²}| → ℂP²` from the nine-vertex triangulation `cp2Nine` that sends points
with disjoint supports to different points. The solid torus `Y₀₃` of
`TopComb.Embedding.KuehnelBanchoff.SolidTorus` goes to `[1 : u : w]`; its two images under the
rotation `v ↦ v + 3` of the vertices go to the images of `[1 : u : w]` under the cyclic
permutation of the homogeneous coordinates. The three pieces meet in the torus `C`, where the
cocycle relation of `u` makes them agree. The rest of `|Σ_{ℂP²}|` consists of three cones from
the special vertices `0, 3, 6`; a cone point at height `c` over a point `y` of the union of the
three solid tori goes to the point of `ℂP²` whose affine coordinates are `(1 - c)` times those of
the image of `y`.
-/

noncomputable section

open Finset Metric Projectivization Topology Filter
open scoped LinearAlgebra.Projectivization

namespace TopComb.Embedding.KuehnelBanchoff

/-! ### The union of the three solid tori -/

theorem sh_zero (x : Pt) : sh x 0 = x 3 := rfl
theorem sh_three (x : Pt) : sh x 3 = x 6 := rfl
theorem sh_six (x : Pt) : sh x 6 = x 0 := rfl

theorem Y0_subset_KS : Y0 ⊆ KS := fun _ hx => hx.elim (·.1) (·.1)

theorem inY_of_mem_Y0 {x : Pt} (hx : x ∈ Y0) : InY (supp x) := by
  rcases hx with ⟨-, -, -, hf⟩ | ⟨-, ht⟩
  · exact Or.inl hf
  · exact Or.inr ht

theorem specials_of_mem_Y0 {x : Pt} (hx : x ∈ Y0) :
    (x 0 = x 3 ∧ x 6 ≤ x 0) ∨ (x 0 = 0 ∧ x 3 = 0 ∧ x 6 = 0) := by
  rcases hx with ⟨-, h03, h60, -⟩ | ⟨-, ht⟩
  · exact Or.inl ⟨h03, h60⟩
  · exact Or.inr (specials_eq_zero_of_inTet ht)

theorem mem_Y0_of_zero {x : Pt} (hx : x ∈ KS) (h0 : x 0 = 0) (h3 : x 3 = 0) (h6 : x 6 = 0)
    (hy : InY (supp x)) : x ∈ Y0 := by
  rcases hy with hf | ht
  · exact Or.inl ⟨hx, h0.trans h3.symm, by rw [h0, h6], hf⟩
  · exact Or.inr ⟨hx, ht⟩

theorem mem_B2_of_pos {x : Pt} (hx : x ∈ KS) (h03 : x 0 = x 3) (h60 : x 6 ≤ x 0)
    (h0 : 0 < x 0) : x ∈ B2 := by
  refine ⟨hx, h03, h60, ?_⟩
  have : supp x ∪ {0, 3} = supp x := by
    apply Finset.union_eq_left.2
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact mem_supp.2 h0.ne'
    · exact mem_supp.2 (by rw [← h03]; exact h0.ne')
  rw [this]
  exact KS_face hx

theorem mem_C_of_pos {x : Pt} (hx : x ∈ KS) (h03 : x 0 = x 3) (h36 : x 3 = x 6) (h0 : 0 < x 0) :
    x ∈ C := by
  refine ⟨hx, h03, h36, ?_⟩
  have hsp := specials_subset_supp h03 h36 h0.ne'
  have hs : supp x \ specials ∈ plain.powerset := by
    rw [Finset.mem_powerset]
    intro v hv
    rw [Finset.mem_sdiff] at hv
    refine mem_plain_of_ne v ?_ ?_ ?_ <;> rintro rfl <;> exact hv.2 (by simp [specials])
  have heq : supp x \ specials ∪ specials = supp x := Finset.sdiff_union_of_subset hsp
  obtain ⟨i, -, hi⟩ := specials_face _ hs (by rw [heq]; exact KS_face hx)
  exact ⟨i, by rwa [heq] at hi⟩

/-- Two consecutive solid tori meet in the torus `C`. -/
theorem mem_C_of_mem_Y0_of_sh {x : Pt} (hx : x ∈ Y0) (hs : sh x ∈ Y0) : x ∈ C := by
  have hK := Y0_subset_KS hx
  have h0' := KS_nonneg hK 0
  have h3' := KS_nonneg hK 3
  have h6' := KS_nonneg hK 6
  have h1 := specials_of_mem_Y0 hx
  have h2 := specials_of_mem_Y0 hs
  simp only [sh_zero, sh_three, sh_six] at h2
  have h036 : x 0 = x 3 ∧ x 3 = x 6 := by
    rcases h1 with ⟨a, b⟩ | ⟨a, b, c⟩ <;> rcases h2 with ⟨d, e⟩ | ⟨d, e, f⟩ <;>
      constructor <;> linarith
  by_cases h0 : x 0 = 0
  · have h3 : x 3 = 0 := by linarith [h036.1]
    have h6 : x 6 = 0 := by linarith [h036.2]
    refine mem_C_of_specials hK h0 h3 h6 ?_
    exact overlap_plain _ (subset_plain_of_specials h0 h3 h6) (inY_of_mem_Y0 hx)
      (by rw [← supp_sh]; exact inY_of_mem_Y0 hs)
  · exact mem_C_of_pos hK h036.1 h036.2 (lt_of_le_of_ne h0' (Ne.symm h0))

theorem mem_C_of_sh {x : Pt} (hx : sh x ∈ C) : x ∈ C := by
  have := sh_mem_C (sh_mem_C hx)
  rwa [sh_sh_sh] at this

/-- The union of the three solid tori. -/
def Y : Set Pt := {x | x ∈ Y0 ∨ sh x ∈ Y0 ∨ sh (sh x) ∈ Y0}

theorem isClosed_Y : IsClosed Y :=
  isClosed_Y0.union ((isClosed_Y0.preimage continuous_sh).union
    (isClosed_Y0.preimage (continuous_sh.comp continuous_sh)))

theorem Y_subset_KS {x : Pt} (hx : x ∈ Y) : x ∈ KS := by
  rcases hx with h | h | h
  · exact Y0_subset_KS h
  · exact mem_KS_of_sh_mem (Y0_subset_KS h)
  · exact mem_KS_of_sh_mem (mem_KS_of_sh_mem (Y0_subset_KS h))

theorem sh_mem_Y {x : Pt} (hx : x ∈ Y) : sh x ∈ Y := by
  rcases hx with h | h | h
  · exact Or.inr (Or.inr (by rwa [sh_sh_sh]))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

theorem mem_Y_of_sh {x : Pt} (hx : sh x ∈ Y) : x ∈ Y := by
  have := sh_mem_Y (sh_mem_Y hx)
  rwa [sh_sh_sh] at this

theorem C_subset_Y {x : Pt} (hx : x ∈ C) : x ∈ Y := Or.inl (C_subset_Y0 hx)

/-! ### Heights over the special vertices -/

/-- The height of a point over the special vertex `0`. -/
def c0 (x : Pt) : ℝ := x 0 - max (x 3) (x 6)

theorem continuous_c0 : Continuous c0 :=
  (continuous_apply 0).sub ((continuous_apply 3).max (continuous_apply 6))

theorem c0_sh (x : Pt) : c0 (sh x) = x 3 - max (x 6) (x 0) := rfl

theorem c0_sh_sh (x : Pt) : c0 (sh (sh x)) = x 6 - max (x 0) (x 3) := rfl

private theorem three_cases {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h1 : a - max b c ≤ 0) (h2 : b - max c a ≤ 0) (h3 : c - max a b ≤ 0) :
    (a = b ∧ c ≤ a ∧ 0 < a) ∨ (b = c ∧ a ≤ b ∧ 0 < b) ∨ (c = a ∧ b ≤ c ∧ 0 < c) ∨
      (a = 0 ∧ b = 0 ∧ c = 0) := by
  rw [sub_nonpos, le_max_iff] at h1 h2 h3
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    rcases ha.lt_or_eq with ha' | ha' <;> rcases hb.lt_or_eq with hb' | hb' <;>
    rcases hc.lt_or_eq with hc' | hc' <;>
    first
    | exact Or.inl ⟨by linarith, by linarith, by linarith⟩
    | exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith, by linarith⟩))

/-- A point of `|Σ|` whose largest special coordinate is attained twice, or which has no special
coordinate, lies in the union of the three solid tori. -/
theorem mem_Y_of_le {x : Pt} (hx : x ∈ KS) (h1 : c0 x ≤ 0) (h2 : c0 (sh x) ≤ 0)
    (h3 : c0 (sh (sh x)) ≤ 0) : x ∈ Y := by
  rw [c0] at h1
  rw [c0_sh] at h2
  rw [c0_sh_sh] at h3
  rcases three_cases (KS_nonneg hx 0) (KS_nonneg hx 3) (KS_nonneg hx 6) h1 h2 h3 with
    ⟨h, h', hp⟩ | ⟨h, h', hp⟩ | ⟨h, h', hp⟩ | ⟨a, b, c⟩
  · exact Or.inl (Or.inl (mem_B2_of_pos hx h h' hp))
  · exact Or.inr (Or.inl (Or.inl (mem_B2_of_pos (sh_mem_KS hx) h h' hp)))
  · exact Or.inr (Or.inr (Or.inl (mem_B2_of_pos (sh_mem_KS (sh_mem_KS hx)) h h' hp)))
  · have hs := subset_plain_of_specials a b c
    rcases cover_plain _ hs (KS_face hx) with h | h | h
    · exact Or.inl (mem_Y0_of_zero hx a b c h)
    · exact Or.inr (Or.inl (mem_Y0_of_zero (sh_mem_KS hx) b c a (by rwa [supp_sh])))
    · exact Or.inr (Or.inr (mem_Y0_of_zero (sh_mem_KS (sh_mem_KS hx)) c a b
        (by rwa [supp_sh, supp_sh])))

theorem mem_Y_of_c0_eq_zero {x : Pt} (hx : x ∈ KS) (h : c0 x = 0) : x ∈ Y := by
  have hm : x 0 = max (x 3) (x 6) := sub_eq_zero.1 h
  refine mem_Y_of_le hx h.le ?_ ?_
  · rw [c0_sh, sub_nonpos]
    calc x 3 ≤ max (x 3) (x 6) := le_max_left _ _
      _ = x 0 := hm.symm
      _ ≤ max (x 6) (x 0) := le_max_right _ _
  · rw [c0_sh_sh, sub_nonpos]
    calc x 6 ≤ max (x 3) (x 6) := le_max_right _ _
      _ = x 0 := hm.symm
      _ ≤ max (x 0) (x 3) := le_max_left _ _

theorem c0_nonpos_of_mem_Y {x : Pt} (hx : x ∈ Y) : c0 x ≤ 0 := by
  rw [c0, sub_nonpos]
  rcases hx with h | h | h
  · rcases specials_of_mem_Y0 h with ⟨a, -⟩ | ⟨a, b, -⟩
    · exact a.le.trans (le_max_left _ _)
    · rw [a, b]
      exact le_max_left _ _
  · have h2 := specials_of_mem_Y0 h
    simp only [sh_zero, sh_three, sh_six] at h2
    rcases h2 with ⟨-, b⟩ | ⟨-, -, c⟩
    · exact b.trans (le_max_left _ _)
    · rw [c]
      exact le_max_of_le_left (KS_nonneg (mem_KS_of_sh_mem (Y0_subset_KS h)) 3)
  · have h2 := specials_of_mem_Y0 h
    simp only [sh_zero, sh_three, sh_six] at h2
    rcases h2 with ⟨a, -⟩ | ⟨-, b, -⟩
    · exact a.symm.le.trans (le_max_right _ _)
    · rw [b]
      exact le_max_of_le_left
        (KS_nonneg (mem_KS_of_sh_mem (mem_KS_of_sh_mem (Y0_subset_KS h))) 3)

theorem c0_eq_zero_of_sh {x : Pt} (h1 : 0 ≤ c0 x) (h2 : 0 ≤ c0 (sh x)) : c0 x = 0 := by
  rw [c0, sub_nonneg, max_le_iff] at h1
  rw [c0_sh, sub_nonneg, max_le_iff] at h2
  rw [c0, sub_eq_zero]
  exact le_antisymm (h2.2.trans (le_max_left _ _)) (max_le h1.1 h1.2)

theorem c0_eq_zero_of_sh_sh {x : Pt} (h1 : 0 ≤ c0 x) (h2 : 0 ≤ c0 (sh (sh x))) : c0 x = 0 := by
  rw [c0, sub_nonneg, max_le_iff] at h1
  rw [c0_sh_sh, sub_nonneg, max_le_iff] at h2
  rw [c0, sub_eq_zero]
  exact le_antisymm (h2.1.trans (le_max_right _ _)) (max_le h1.1 h1.2)

theorem c0_le_one {x : Pt} (hx : x ∈ KS) : c0 x ≤ 1 := by
  have h0 : x 0 ≤ 1 := by
    rw [← KS_sum hx]
    exact Finset.single_le_sum (fun v _ => KS_nonneg hx v) (Finset.mem_univ 0)
  have : 0 ≤ max (x 3) (x 6) := le_max_of_le_left (KS_nonneg hx 3)
  rw [c0]
  linarith

/-! ### Homogeneous coordinates -/

/-- The projective plane `ℙ(ℂ³)`. -/
abbrev P2 := ℙ ℂ (Fin 3 → ℂ)

/-- Homogeneous coordinates `[1 : u : w]` on `Y₀₃`. -/
def V0 (x : Pt) : Fin 3 → ℂ := ![1, u x, w x]

theorem V0_zero (x : Pt) : V0 x 0 = 1 := rfl
theorem V0_one (x : Pt) : V0 x 1 = u x := rfl
theorem V0_two (x : Pt) : V0 x 2 = w x := rfl

theorem V0_ne_zero (x : Pt) : V0 x ≠ 0 := fun h => one_ne_zero (congrFun h 0)

theorem norm_V0_le (x : Pt) (i : Fin 3) : ‖V0 x i‖ ≤ 1 := by
  fin_cases i
  · simp [V0]
  · simp [V0, norm_u]
  · simpa [V0] using norm_w_le x

/-- The map on `Y₀₃`. -/
def Φ0 (x : Pt) : P2 := Projectivization.mk ℂ (V0 x) (V0_ne_zero x)

/-- The cyclic permutation `(z₀, z₁, z₂) ↦ (z₂, z₀, z₁)` of the homogeneous coordinates. -/
def rotL : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) := LinearMap.funLeft ℂ ℂ (fun i : Fin 3 => i - 1)

theorem rotL_apply (v : Fin 3 → ℂ) (i : Fin 3) : rotL v i = v (i - 1) := rfl

theorem rotL_injective : Function.Injective rotL :=
  LinearMap.funLeft_injective_of_surjective _ _ _ fun i => ⟨i + 1, by simp⟩

theorem rotL_ne_zero {v : Fin 3 → ℂ} (hv : v ≠ 0) : rotL v ≠ 0 :=
  fun h => hv (rotL_injective (h.trans (map_zero rotL).symm))

/-- The cyclic permutation of the homogeneous coordinates, on `ℙ(ℂ³)`. -/
def R : P2 → P2 := Projectivization.map rotL rotL_injective

theorem R_mk (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    R (Projectivization.mk ℂ v hv) = Projectivization.mk ℂ (rotL v) (rotL_ne_zero hv) := rfl

theorem continuous_R : Continuous R :=
  continuous_map rotL_injective (LinearMap.continuous_of_finiteDimensional _)

theorem R_injective : Function.Injective R := map_injective _ rotL_injective

private theorem sub_one_thrice : ∀ i : Fin 3, i - 1 - 1 - 1 = i := by decide

theorem R_R_R (p : P2) : R (R (R p)) = p := by
  induction p using Projectivization.ind with | h v hv =>
  rw [R_mk, R_mk, R_mk]
  congr 1
  funext i
  simp only [rotL_apply, sub_one_thrice]

theorem continuousOn_mk {s : Set Pt} {f : Pt → Fin 3 → ℂ} (hf : ContinuousOn f s)
    (h0 : ∀ x, f x ≠ 0) : ContinuousOn (fun x => Projectivization.mk ℂ (f x) (h0 x)) s := by
  rw [continuousOn_iff_continuous_domRestrict] at hf ⊢
  exact continuous_mk hf (fun x => h0 x)

/-! ### Comparing the moduli of homogeneous coordinates -/

/-- The `i`-th homogeneous coordinate of `p` has smaller modulus than the `j`-th one. -/
def Lt (p : P2) (i j : Fin 3) : Prop := ‖p.rep i‖ < ‖p.rep j‖

theorem lt_mk {v : Fin 3 → ℂ} (hv : v ≠ 0) (i j : Fin 3) :
    Lt (Projectivization.mk ℂ v hv) i j ↔ ‖v i‖ < ‖v j‖ := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep ℂ v hv
  unfold Lt
  rw [← ha]
  simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, norm_mul]
  exact mul_lt_mul_iff_right₀ (norm_pos_iff.2 a.ne_zero)

theorem lt_R {p : P2} {i j : Fin 3} : Lt (R p) i j ↔ Lt p (i - 1) (j - 1) := by
  induction p using Projectivization.ind with | h v hv =>
  rw [R_mk, lt_mk, lt_mk]
  rfl

theorem not_lt_and_lt {p : P2} {i j : Fin 3} (h : Lt p i j) (h' : Lt p j i) : False :=
  lt_asymm h h'

/-- The `k`-th homogeneous coordinate has the smallest modulus. -/
def SmallAt (p : P2) (k : Fin 3) : Prop := ∀ i, i ≠ k → Lt p k i

/-- The `a`-th and the `b`-th homogeneous coordinates have the largest modulus. -/
def Max2 (p : P2) (a b : Fin 3) : Prop := a ≠ b ∧ ∀ i, ¬ Lt p a i ∧ ¬ Lt p b i

private theorem fin3_sub_one : ∀ i k : Fin 3, i ≠ k + 1 → i - 1 ≠ k := by decide

private theorem fin3_add_one : ∀ k : Fin 3, k + 1 - 1 = k := by decide

private theorem fin3_add_one_ne : ∀ a b : Fin 3, a ≠ b → a + 1 ≠ b + 1 := by decide

theorem SmallAt.R {p : P2} {k : Fin 3} (h : SmallAt p k) : SmallAt (R p) (k + 1) := by
  intro i hi
  rw [lt_R, fin3_add_one]
  exact h _ (fin3_sub_one i k hi)

theorem Max2.R {p : P2} {a b : Fin 3} (h : Max2 p a b) : Max2 (R p) (a + 1) (b + 1) :=
  ⟨fin3_add_one_ne a b h.1, fun i => by
    rw [lt_R, lt_R, fin3_add_one, fin3_add_one]
    exact h.2 _⟩

theorem max2_Φ0 (x : Pt) : Max2 (Φ0 x) 0 1 := by
  refine ⟨by decide, fun i => ?_⟩
  rw [Φ0, lt_mk, lt_mk, V0_zero, V0_one, norm_u, norm_one]
  exact ⟨(norm_V0_le x i).not_gt, (norm_V0_le x i).not_gt⟩

theorem smallAt_Φ0 {x : Pt} (hx : x ∉ C) : SmallAt (Φ0 x) 2 := by
  intro i hi
  rw [Φ0, lt_mk, V0_two]
  fin_cases i
  · simpa [V0] using norm_w_lt hx
  · simpa [V0, norm_u] using norm_w_lt hx
  · exact absurd rfl hi

theorem not_lt_Φ0 {x : Pt} (hx : x ∈ C) (i j : Fin 3) : ¬ Lt (Φ0 x) i j := by
  have h : ∀ k, ‖V0 x k‖ = 1 := by
    intro k
    fin_cases k
    · simp [V0]
    · simp [V0, norm_u]
    · simpa [V0] using norm_w_of_mem_C hx
  rw [Φ0, lt_mk, h, h]
  exact lt_irrefl _

private theorem fin3_add_one_ne_self : ∀ k : Fin 3, k + 1 ≠ k := by decide

theorem SmallAt.lt {p : P2} {k : Fin 3} (h : SmallAt p k) : Lt p k (k + 1) :=
  h _ (fin3_add_one_ne_self k)

theorem SmallAt.eq {p : P2} {k l : Fin 3} (h : SmallAt p k) (h' : SmallAt p l) : k = l := by
  by_contra hkl
  exact not_lt_and_lt (h l (Ne.symm hkl)) (h' k hkl)

theorem Φ0_inj {x y : Pt} (h : Φ0 x = Φ0 y) : u x = u y ∧ w x = w y := by
  rw [Φ0, Φ0, mk_eq_mk_iff'] at h
  obtain ⟨a, ha⟩ := h
  have h0 := congrFun ha 0
  have h1 := congrFun ha 1
  have h2 := congrFun ha 2
  simp only [Pi.smul_apply, smul_eq_mul, V0_zero, V0_one, V0_two, mul_one] at h0 h1 h2
  subst h0
  simp only [one_mul] at h1 h2
  exact ⟨h1.symm, h2.symm⟩

/-! ### The map on the three solid tori -/

theorem rotL_V0 (x : Pt) : rotL (V0 x) = ![w x, 1, u x] := by
  funext i
  fin_cases i <;> rfl

theorem rotL_rotL_V0 (x : Pt) : rotL (rotL (V0 x)) = ![u x, w x, 1] := by
  funext i
  fin_cases i <;> rfl

/-- On the torus `C` the three formulas agree. -/
theorem Φ0_eq_R {x : Pt} (hx : x ∈ C) : Φ0 x = R (Φ0 (sh x)) := by
  rw [Φ0, Φ0, R_mk, mk_eq_mk_iff']
  refine ⟨u x, ?_⟩
  have hc := u_cocycle hx
  have hw := w_of_mem_C hx
  have hw' := w_of_mem_C (sh_mem_C hx)
  rw [rotL_V0]
  funext i
  fin_cases i
  · simp only [Pi.smul_apply, smul_eq_mul]
    show u x * w (sh x) = 1
    rw [hw', ← mul_assoc, hc]
  · simp only [Pi.smul_apply, smul_eq_mul]
    show u x * 1 = u x
    rw [mul_one]
  · simp only [Pi.smul_apply, smul_eq_mul]
    show u x * u (sh x) = w x
    rw [hw]

open Classical in
/-- The map on the union of the three solid tori. -/
def gY (x : Pt) : P2 :=
  if x ∈ Y0 then Φ0 x else if sh x ∈ Y0 then R (Φ0 (sh x)) else R (R (Φ0 (sh (sh x))))

theorem gY_of_Y0 {x : Pt} (h : x ∈ Y0) : gY x = Φ0 x := by
  simp [gY, h]

theorem gY_of_sh {x : Pt} (h : sh x ∈ Y0) : gY x = R (Φ0 (sh x)) := by
  rw [gY]
  split_ifs with h0
  · exact Φ0_eq_R (mem_C_of_mem_Y0_of_sh h0 h)
  · rfl

theorem gY_of_sh_sh {x : Pt} (h : sh (sh x) ∈ Y0) : gY x = R (R (Φ0 (sh (sh x)))) := by
  rw [gY]
  split_ifs with h0 h1
  · have hC : sh (sh x) ∈ C := mem_C_of_mem_Y0_of_sh h (by rwa [sh_sh_sh])
    have hxC : x ∈ C := mem_C_of_sh (mem_C_of_sh hC)
    rw [Φ0_eq_R hxC, Φ0_eq_R (sh_mem_C hxC)]
  · rw [Φ0_eq_R (mem_C_of_mem_Y0_of_sh h1 h)]
  · rfl

/-- The map on `Y` intertwines the rotation of the vertices with the cyclic permutation of the
homogeneous coordinates. -/
theorem gY_sh {x : Pt} (hx : x ∈ Y) : gY x = R (gY (sh x)) := by
  rcases hx with h | h | h
  · rw [gY_of_Y0 h, gY_of_sh_sh (show sh (sh (sh x)) ∈ Y0 by rwa [sh_sh_sh]), sh_sh_sh,
      R_R_R]
  · rw [gY_of_sh h, gY_of_Y0 h]
  · rw [gY_of_sh_sh h, gY_of_sh h]

theorem continuousOn_V0 : ContinuousOn V0 Y0 := by
  refine continuousOn_pi.2 fun i => ?_
  fin_cases i
  · exact continuousOn_const
  · exact continuousOn_u
  · exact continuous_w.continuousOn

theorem continuousOn_Φ0 : ContinuousOn Φ0 Y0 := continuousOn_mk continuousOn_V0 V0_ne_zero

theorem continuousOn_gY : ContinuousOn gY Y := by
  have h1 : ContinuousOn gY Y0 := continuousOn_Φ0.congr fun x hx => gY_of_Y0 hx
  have h2 : ContinuousOn gY (sh ⁻¹' Y0) :=
    (continuous_R.comp_continuousOn (continuousOn_Φ0.comp continuous_sh.continuousOn
      fun _ hx => hx)).congr fun x hx => gY_of_sh hx
  have h3 : ContinuousOn gY ((sh ∘ sh) ⁻¹' Y0) :=
    (continuous_R.comp_continuousOn (continuous_R.comp_continuousOn
      (continuousOn_Φ0.comp (continuous_sh.comp continuous_sh).continuousOn
        fun _ hx => hx))).congr fun x hx => gY_of_sh_sh hx
  exact h1.union_of_isClosed (h2.union_of_isClosed h3 (isClosed_Y0.preimage continuous_sh)
    (isClosed_Y0.preimage (continuous_sh.comp continuous_sh))) isClosed_Y0
    ((isClosed_Y0.preimage continuous_sh).union
      (isClosed_Y0.preimage (continuous_sh.comp continuous_sh)))

/-! ### Separation on the three solid tori -/

theorem max2_gY {x : Pt} (hx : x ∈ Y) : ∃ a b, Max2 (gY x) a b := by
  rcases hx with h | h | h
  · exact ⟨0, 1, gY_of_Y0 h ▸ max2_Φ0 x⟩
  · exact ⟨_, _, gY_of_sh h ▸ (max2_Φ0 (sh x)).R⟩
  · exact ⟨_, _, gY_of_sh_sh h ▸ (max2_Φ0 (sh (sh x))).R.R⟩

theorem smallAt_gY {x : Pt} (hx : x ∈ Y) (hC : x ∉ C) : ∃ k, SmallAt (gY x) k := by
  rcases hx with h | h | h
  · exact ⟨2, gY_of_Y0 h ▸ smallAt_Φ0 hC⟩
  · exact ⟨_, gY_of_sh h ▸ (smallAt_Φ0 fun h' => hC (mem_C_of_sh h')).R⟩
  · exact ⟨_, gY_of_sh_sh h ▸ (smallAt_Φ0 fun h' => hC (mem_C_of_sh (mem_C_of_sh h'))).R.R⟩

theorem disjoint_supp_sh {x y : Pt} (hd : Disjoint (supp x) (supp y)) :
    Disjoint (supp (sh x)) (supp (sh y)) := by
  rw [supp_sh, supp_sh, back, back]
  exact Finset.disjoint_map _ |>.2 hd

theorem gY_ne_of_Y0 {x y : Pt} (hx : x ∈ Y0) (hxC : x ∉ C) (hy : y ∈ Y) (hyC : y ∉ C)
    (hd : Disjoint (supp x) (supp y)) : gY x ≠ gY y := by
  intro h
  have hsx : SmallAt (gY y) 2 := h ▸ gY_of_Y0 hx ▸ smallAt_Φ0 hxC
  rcases hy with hy | hy | hy
  · rw [gY_of_Y0 hx, gY_of_Y0 hy] at h
    exact u_ne_of_disjoint hx hxC hy hyC hd (Φ0_inj h).1
  · have := (smallAt_Φ0 fun h' => hyC (mem_C_of_sh h')).R
    rw [← gY_of_sh hy] at this
    exact absurd (this.eq hsx) (by decide)
  · have := (smallAt_Φ0 fun h' => hyC (mem_C_of_sh (mem_C_of_sh h'))).R.R
    rw [← gY_of_sh_sh hy] at this
    exact absurd (this.eq hsx) (by decide)

theorem gY_ne_of_not_C {x y : Pt} (hx : x ∈ Y) (hxC : x ∉ C) (hy : y ∈ Y) (hyC : y ∉ C)
    (hd : Disjoint (supp x) (supp y)) : gY x ≠ gY y := by
  have step : ∀ {x y : Pt}, x ∈ Y → y ∈ Y → gY x = gY y → gY (sh x) = gY (sh y) :=
    fun hx hy h => R_injective (by rw [← gY_sh hx, ← gY_sh hy, h])
  have hxC' : sh x ∉ C := fun h => hxC (mem_C_of_sh h)
  have hyC' : sh y ∉ C := fun h => hyC (mem_C_of_sh h)
  intro h
  rcases show x ∈ Y from hx with h0 | h0 | h0
  · exact gY_ne_of_Y0 h0 hxC hy hyC hd h
  · exact gY_ne_of_Y0 h0 hxC' (sh_mem_Y hy) hyC' (disjoint_supp_sh hd) (step hx hy h)
  · exact gY_ne_of_Y0 h0 (fun h => hxC' (mem_C_of_sh h)) (sh_mem_Y (sh_mem_Y hy))
      (fun h => hyC' (mem_C_of_sh h)) (disjoint_supp_sh (disjoint_supp_sh hd))
      (step (sh_mem_Y hx) (sh_mem_Y hy) (step hx hy h))

/-- Points of `Y` with disjoint supports have different images. -/
theorem gY_ne {x y : Pt} (hx : x ∈ Y) (hy : y ∈ Y) (hd : Disjoint (supp x) (supp y)) :
    gY x ≠ gY y := by
  by_cases hxC : x ∈ C <;> by_cases hyC : y ∈ C
  · intro h
    rw [gY_of_Y0 (C_subset_Y0 hxC), gY_of_Y0 (C_subset_Y0 hyC)] at h
    obtain ⟨hu, hw⟩ := Φ0_inj h
    rw [w_of_mem_C hxC, w_of_mem_C hyC, hu] at hw
    have hne : u y ≠ 0 := fun h0 => by simpa [h0] using norm_u y
    rcases u_ne_or_ne_of_disjoint_C hxC hyC hd with h' | h'
    · exact h' hu
    · exact h' (mul_left_cancel₀ hne hw)
  · intro h
    obtain ⟨k, hk⟩ := smallAt_gY hy hyC
    rw [← h, gY_of_Y0 (C_subset_Y0 hxC)] at hk
    exact not_lt_Φ0 hxC _ _ hk.lt
  · intro h
    obtain ⟨k, hk⟩ := smallAt_gY hx hxC
    rw [h, gY_of_Y0 (C_subset_Y0 hyC)] at hk
    exact not_lt_Φ0 hyC _ _ hk.lt
  · exact gY_ne_of_not_C hx hxC hy hyC hd

/-! ### The cones over the special vertices -/

/-- The special vertex `e₀`. -/
def e0 : Pt := Pi.single 0 1

/-- The cone over `e₀`: the points whose coordinate `0` is at least the coordinates `3`, `6`. -/
def Cone0 : Set Pt := {x | x ∈ KS ∧ 0 ≤ c0 x ∧ facetFace cp2NineFacets (supp x ∪ {0})}

/-- The base of the cone over `e₀`. -/
def Z0 : Set Pt := {x | x ∈ KS ∧ c0 x = 0 ∧ facetFace cp2NineFacets (supp x ∪ {0})}

/-- The base point of a point of the cone over `e₀`. -/
def yc (x : Pt) : Pt := (1 - c0 x)⁻¹ • (x - c0 x • e0)

theorem isClosed_Cone0 : IsClosed Cone0 :=
  isClosed_KS.inter ((isClosed_le continuous_const continuous_c0).inter
    (isClosed_facetFace_union _))

theorem mem_Cone0_of_pos {x : Pt} (hx : x ∈ KS) (h : 0 < c0 x) : x ∈ Cone0 := by
  refine ⟨hx, h.le, ?_⟩
  have h0 : 0 ∈ supp x := by
    rw [mem_supp]
    have : 0 ≤ max (x 3) (x 6) := le_max_of_le_left (KS_nonneg hx 3)
    rw [c0] at h
    exact (by linarith : 0 < x 0).ne'
  rw [Finset.union_eq_left.2 (Finset.singleton_subset_iff.2 h0)]
  exact KS_face hx

theorem pos_zero_of_c0_pos {x : Pt} (hx : x ∈ KS) (h : 0 < c0 x) : 0 < x 0 := by
  have : 0 ≤ max (x 3) (x 6) := le_max_of_le_left (KS_nonneg hx 3)
  rw [c0] at h
  linarith

theorem yc_of_c0_eq_zero {x : Pt} (h : c0 x = 0) : yc x = x := by
  simp [yc, h]

theorem yc_apply_zero (x : Pt) : yc x 0 = (1 - c0 x)⁻¹ * max (x 3) (x 6) := by
  simp only [yc, e0, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  congr 1
  rw [c0]
  ring

theorem yc_apply_of_ne (x : Pt) {v : Fin 9} (hv : v ≠ 0) : yc x v = (1 - c0 x)⁻¹ * x v := by
  simp [yc, e0, Pi.single_eq_of_ne hv]

theorem supp_yc_subset (x : Pt) : supp (yc x) ⊆ supp x ∪ {0} := by
  intro v hv
  by_cases h : v = 0
  · simp [h]
  · rw [mem_supp, yc_apply_of_ne x h] at hv
    exact Finset.mem_union_left _ (mem_supp.2 (right_ne_zero_of_mul hv))

theorem yc_mem_Z0 {x : Pt} (hx : x ∈ Cone0) (hc : c0 x < 1) : yc x ∈ Z0 := by
  obtain ⟨hK, h0, hf⟩ := hx
  have hpos : 0 < (1 - c0 x)⁻¹ := inv_pos.2 (by linarith)
  have hne : (1 - c0 x) ≠ 0 := by linarith
  have hnn : ∀ v, 0 ≤ yc x v := by
    intro v
    by_cases h : v = 0
    · rw [h, yc_apply_zero]
      exact mul_nonneg hpos.le (le_max_of_le_left (KS_nonneg hK 3))
    · rw [yc_apply_of_ne x h]
      exact mul_nonneg hpos.le (KS_nonneg hK v)
  have hsum : ∑ v, yc x v = 1 := by
    simp only [yc, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, KS_sum hK, e0,
      Finset.sum_pi_single']
    simp only [Finset.mem_univ, ite_true, mul_one]
    field_simp
  have hface : facetFace cp2NineFacets (supp (yc x) ∪ {0}) := by
    refine facetFace_mono ?_ hf
    exact Finset.union_subset (supp_yc_subset x) Finset.subset_union_right
  have hne' : (supp (yc x)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : ∀ v, yc x v = 0 := fun v => notMem_supp.1 (by rw [hemp]; exact Finset.notMem_empty v)
    simp [this] at hsum
  refine ⟨⟨hnn, hsum, hne', facetFace_mono Finset.subset_union_left hface⟩, ?_, hface⟩
  rw [c0, yc_apply_zero, yc_apply_of_ne x (by decide), yc_apply_of_ne x (by decide),
    mul_max_of_nonneg _ _ hpos.le, sub_self]

theorem Z0_subset_Y {y : Pt} (hy : y ∈ Z0) : y ∈ Y := mem_Y_of_c0_eq_zero hy.1 hy.2.1

theorem Z0_subset_Cone0 {y : Pt} (hy : y ∈ Z0) : y ∈ Cone0 := ⟨hy.1, hy.2.1.ge, hy.2.2⟩

theorem back_zero : back {0} = {6} := by decide

theorem sh_mem_C_of_Z0 {y : Pt} (hy : y ∈ Z0) (hs : sh y ∈ Y0) : sh y ∈ C := by
  obtain ⟨hK, hc, hf⟩ := hy
  have hm : y 0 = max (y 3) (y 6) := sub_eq_zero.1 hc
  have h2 := specials_of_mem_Y0 hs
  simp only [sh_zero, sh_three, sh_six] at h2
  have hzero : y 3 = 0 → sh y ∈ C := by
    intro h3
    have h6 : y 6 = 0 := by
      rcases h2 with ⟨a, -⟩ | ⟨-, b, -⟩
      · rw [← a, h3]
      · exact b
    have h0 : y 0 = 0 := by rw [hm, h3, h6, max_self]
    have hsK := sh_mem_KS hK
    refine mem_C_of_specials hsK h3 h6 h0 ?_
    rw [supp_sh]
    refine six_plain _ ?_ (by rw [← supp_sh]; exact inY_of_mem_Y0 hs) ?_
    · rw [← supp_sh]
      exact subset_plain_of_specials h3 h6 h0
    · rw [← back_zero, ← back_union, facetFace_back_iff]
      exact hf
  rcases h2 with ⟨a, b⟩ | ⟨a, -, -⟩
  · by_cases h3 : y 3 = 0
    · exact hzero h3
    · have hm' : y 0 = y 3 := by rw [hm, ← a, max_self]
      exact mem_C_of_pos (sh_mem_KS hK) a (show y 6 = y 0 by rw [hm', a])
        (lt_of_le_of_ne (KS_nonneg hK 3) (Ne.symm h3))
  · exact hzero a

/-- On the base of the cone over `e₀`, the image has a representative whose coordinate `0` has
modulus `1` and whose other coordinates have modulus at most `1`. -/
theorem rep_gY_of_Z0 {y : Pt} (hy : y ∈ Z0) :
    ∃ v : Fin 3 → ℂ, ∃ hv : v ≠ 0, gY y = Projectivization.mk ℂ v hv ∧ ‖v 0‖ = 1 ∧
      ∀ i, ‖v i‖ ≤ 1 := by
  rcases Z0_subset_Y hy with h | h | h
  · exact ⟨V0 y, V0_ne_zero y, gY_of_Y0 h, by simp [V0_zero], norm_V0_le y⟩
  · refine ⟨rotL (V0 (sh y)), rotL_ne_zero (V0_ne_zero _), gY_of_sh h, ?_,
      fun i => by rw [rotL_apply]; exact norm_V0_le _ _⟩
    rw [rotL_V0]
    simpa using norm_w_of_mem_C (sh_mem_C_of_Z0 hy h)
  · refine ⟨rotL (rotL (V0 (sh (sh y)))), rotL_ne_zero (rotL_ne_zero (V0_ne_zero _)),
      gY_of_sh_sh h, ?_, fun i => by rw [rotL_apply, rotL_apply]; exact norm_V0_le _ _⟩
    rw [rotL_rotL_V0]
    simpa using norm_u (sh (sh y))

theorem gY_mem_affineOpen {y : Pt} (hy : y ∈ Z0) : gY y ∈ affineOpen 0 := by
  obtain ⟨v, hv, he, h0, -⟩ := rep_gY_of_Z0 hy
  rw [he, mk_mem_affineOpen_iff]
  intro h
  rw [h, norm_zero] at h0
  exact zero_ne_one h0

theorem norm_affineChart_le {y : Pt} (hy : y ∈ Z0) :
    ‖affineChart (K := ℂ) 0 (gY y)‖ ≤ 1 := by
  obtain ⟨v, hv, he, h0, hle⟩ := rep_gY_of_Z0 hy
  rw [he, affineChart_mk]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
  rw [norm_div, h0, div_one]
  exact hle _

/-- The affine coordinates at `e₀` of the image of a cone point. -/
def H0 (x : Pt) : Fin 2 → ℂ := ((1 - c0 x : ℝ) : ℂ) • affineChart (K := ℂ) 0 (gY (yc x))

/-- The map on the cone over `e₀`. -/
def G0 (x : Pt) : P2 := (affineChart (K := ℂ) 0).symm (H0 x)

theorem G0_of_Z0 {x : Pt} (hx : x ∈ Z0) : G0 x = gY x := by
  rw [G0, H0, hx.2.1, yc_of_c0_eq_zero hx.2.1, sub_zero, Complex.ofReal_one, one_smul]
  exact (affineChart 0).left_inv (by rw [affineChart_source]; exact gY_mem_affineOpen hx)

theorem norm_H0_le {x : Pt} (hx : x ∈ Cone0) : ‖H0 x‖ ≤ 1 - c0 x := by
  have h1 := c0_le_one hx.1
  rw [H0, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  rcases h1.lt_or_eq with hc | hc
  · calc (1 - c0 x) * ‖affineChart (K := ℂ) 0 (gY (yc x))‖ ≤ (1 - c0 x) * 1 :=
          mul_le_mul_of_nonneg_left (norm_affineChart_le (yc_mem_Z0 hx hc)) (by linarith)
      _ = 1 - c0 x := mul_one _
  · rw [hc, sub_self, zero_mul]

theorem continuousOn_yc : ContinuousOn yc {x | c0 x < 1} := by
  have h1 : ContinuousOn (fun x : Pt => (1 - c0 x)⁻¹) {x | c0 x < 1} :=
    ((continuous_const.sub continuous_c0).continuousOn).inv₀ fun x hx => by
      simp only [Set.mem_ofPred_eq] at hx
      exact sub_ne_zero.2 (ne_of_gt hx)
  have h2 : Continuous fun x : Pt => x - c0 x • e0 :=
    continuous_id.sub (continuous_c0.smul continuous_const)
  exact h1.smul h2.continuousOn

theorem continuousOn_H0 : ContinuousOn H0 Cone0 := by
  intro x hx
  rcases (c0_le_one hx.1).lt_or_eq with hc | hc
  · have hS : Cone0 ∩ {x | c0 x < 1} ∈ 𝓝[Cone0] x :=
      inter_mem_nhdsWithin _ ((isOpen_lt continuous_c0 continuous_const).mem_nhds hc)
    refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hS
    have hY : ContinuousOn (fun x => gY (yc x)) (Cone0 ∩ {x | c0 x < 1}) :=
      continuousOn_gY.comp (continuousOn_yc.mono Set.inter_subset_right)
        fun z hz => Z0_subset_Y (yc_mem_Z0 hz.1 hz.2)
    have hA : ContinuousOn (fun x => affineChart (K := ℂ) 0 (gY (yc x)))
        (Cone0 ∩ {x | c0 x < 1}) :=
      (continuousOn_affineChart 0).comp hY fun z hz => gY_mem_affineOpen (yc_mem_Z0 hz.1 hz.2)
    have hs : Continuous fun x : Pt => ((1 - c0 x : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_const.sub continuous_c0)
    exact (hs.continuousOn.smul hA) x ⟨hx, hc⟩
  · have h0 : H0 x = 0 := by
      rw [H0, hc, sub_self, Complex.ofReal_zero, zero_smul]
    show Tendsto H0 (𝓝[Cone0] x) (𝓝 (H0 x))
    rw [h0]
    refine squeeze_zero_norm' (a := fun z => 1 - c0 z) ?_ ?_
    · exact eventually_nhdsWithin_of_forall fun z hz => norm_H0_le hz
    · have : Tendsto (fun z => 1 - c0 z) (𝓝 x) (𝓝 (1 - c0 x)) :=
        (continuous_const.sub continuous_c0).tendsto x
      rw [hc, sub_self] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this

theorem continuousOn_G0 : ContinuousOn G0 Cone0 :=
  (continuous_affineChart_symm 0).comp_continuousOn continuousOn_H0

/-- The homogeneous coordinate `j` of `p` strictly dominates the other two in modulus. -/
def StrictAt (p : P2) (j : Fin 3) : Prop := ∀ i, i ≠ j → Lt p i j

theorem StrictAt.R {p : P2} {j : Fin 3} (h : StrictAt p j) : StrictAt (R p) (j + 1) := by
  intro i hi
  rw [lt_R, fin3_add_one]
  exact h _ (fin3_sub_one i j hi)

theorem strictAt_G0 {x : Pt} (hx : x ∈ KS) (hc : 0 < c0 x) : StrictAt (G0 x) 0 := by
  have hb := norm_H0_le (mem_Cone0_of_pos hx hc)
  intro i hi
  rw [G0, affineChart_symm_apply, lt_mk, Fin.insertNth_apply_same, norm_one]
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
  rw [← Fin.succAbove_zero, Fin.insertNth_apply_succAbove]
  calc ‖H0 x j‖ ≤ ‖H0 x‖ := norm_le_pi_norm _ _
    _ ≤ 1 - c0 x := hb
    _ < 1 := by linarith

/-! ### The map on `|Σ_{ℂP²}|` -/

open Classical in
/-- The map `|Σ_{ℂP²}| → ℙ(ℂ³)`: on `Y` the map of the solid tori, on the cone over a special
vertex the cone map. -/
def g (x : Pt) : P2 :=
  if x ∈ Y then gY x
  else if 0 ≤ c0 x then G0 x
  else if 0 ≤ c0 (sh x) then R (G0 (sh x))
  else R (R (G0 (sh (sh x))))

theorem g_of_Y {x : Pt} (h : x ∈ Y) : g x = gY x := by
  simp [g, h]

theorem g_of_Cone0 {x : Pt} (h : x ∈ Cone0) : g x = G0 x := by
  by_cases hY : x ∈ Y
  · have hc : c0 x = 0 := le_antisymm (c0_nonpos_of_mem_Y hY) h.2.1
    rw [g_of_Y hY, G0_of_Z0 ⟨h.1, hc, h.2.2⟩]
  · simp [g, hY, h.2.1]

theorem g_of_Cone1 {x : Pt} (h : sh x ∈ Cone0) : g x = R (G0 (sh x)) := by
  have hK : x ∈ KS := mem_KS_of_sh_mem h.1
  by_cases hY : x ∈ Y
  · have hsY := sh_mem_Y hY
    have hc : c0 (sh x) = 0 := le_antisymm (c0_nonpos_of_mem_Y hsY) h.2.1
    rw [g_of_Y hY, G0_of_Z0 ⟨h.1, hc, h.2.2⟩, gY_sh hY]
  · have h0 : ¬ 0 ≤ c0 x := fun h0 => hY (mem_Y_of_c0_eq_zero hK (c0_eq_zero_of_sh h0 h.2.1))
    simp [g, hY, h0, h.2.1]

theorem g_of_Cone2 {x : Pt} (h : sh (sh x) ∈ Cone0) : g x = R (R (G0 (sh (sh x)))) := by
  have hK : x ∈ KS := mem_KS_of_sh_mem (mem_KS_of_sh_mem h.1)
  by_cases hY : x ∈ Y
  · have hssY := sh_mem_Y (sh_mem_Y hY)
    have hc : c0 (sh (sh x)) = 0 := le_antisymm (c0_nonpos_of_mem_Y hssY) h.2.1
    rw [g_of_Y hY, G0_of_Z0 ⟨h.1, hc, h.2.2⟩, gY_sh hY, gY_sh (sh_mem_Y hY)]
  · have h0 : ¬ 0 ≤ c0 x := fun h0 =>
      hY (mem_Y_of_c0_eq_zero hK (c0_eq_zero_of_sh_sh h0 h.2.1))
    have h1 : ¬ 0 ≤ c0 (sh x) := fun h1 =>
      hY (mem_Y_of_sh (mem_Y_of_c0_eq_zero (sh_mem_KS hK) (c0_eq_zero_of_sh h1 h.2.1)))
    simp [g, hY, h0, h1]

theorem KS_subset_cover {x : Pt} (hx : x ∈ KS) :
    x ∈ Y ∪ (Cone0 ∪ (sh ⁻¹' Cone0 ∪ (sh ∘ sh) ⁻¹' Cone0)) := by
  by_cases hY : x ∈ Y
  · exact Or.inl hY
  · right
    by_cases h0 : 0 < c0 x
    · exact Or.inl (mem_Cone0_of_pos hx h0)
    by_cases h1 : 0 < c0 (sh x)
    · exact Or.inr (Or.inl (mem_Cone0_of_pos (sh_mem_KS hx) h1))
    by_cases h2 : 0 < c0 (sh (sh x))
    · exact Or.inr (Or.inr (mem_Cone0_of_pos (sh_mem_KS (sh_mem_KS hx)) h2))
    exact absurd (mem_Y_of_le hx (not_lt.1 h0) (not_lt.1 h1) (not_lt.1 h2)) hY

theorem continuousOn_g : ContinuousOn g KS := by
  have hY : ContinuousOn g Y := continuousOn_gY.congr fun x hx => g_of_Y hx
  have h0 : ContinuousOn g Cone0 := continuousOn_G0.congr fun x hx => g_of_Cone0 hx
  have h1 : ContinuousOn g (sh ⁻¹' Cone0) :=
    (continuous_R.comp_continuousOn (continuousOn_G0.comp continuous_sh.continuousOn
      fun _ hx => hx)).congr fun x hx => g_of_Cone1 hx
  have h2 : ContinuousOn g ((sh ∘ sh) ⁻¹' Cone0) :=
    (continuous_R.comp_continuousOn (continuous_R.comp_continuousOn
      (continuousOn_G0.comp (continuous_sh.comp continuous_sh).continuousOn
        fun _ hx => hx))).congr fun x hx => g_of_Cone2 hx
  have hc1 : IsClosed (sh ⁻¹' Cone0) := isClosed_Cone0.preimage continuous_sh
  have hc2 : IsClosed ((sh ∘ sh) ⁻¹' Cone0) :=
    isClosed_Cone0.preimage (continuous_sh.comp continuous_sh)
  refine (hY.union_of_isClosed (h0.union_of_isClosed (h1.union_of_isClosed h2 hc1 hc2)
    isClosed_Cone0 (hc1.union hc2)) isClosed_Y
    (isClosed_Cone0.union (hc1.union hc2))).mono fun x hx => KS_subset_cover hx

/-- The special vertices `0, 3, 6`. -/
def spec : Fin 3 → Fin 9 := ![0, 3, 6]

/-- Off `Y`, one homogeneous coordinate of the image dominates, and the corresponding special
coordinate of the point is positive. -/
theorem strictAt_g {x : Pt} (hx : x ∈ KS) (hY : x ∉ Y) :
    ∃ j, StrictAt (g x) j ∧ 0 < x (spec j) := by
  by_cases h0 : 0 ≤ c0 x
  · have hc : 0 < c0 x := lt_of_le_of_ne h0 fun h => hY (mem_Y_of_c0_eq_zero hx h.symm)
    refine ⟨0, ?_, pos_zero_of_c0_pos hx hc⟩
    rw [g_of_Cone0 (mem_Cone0_of_pos hx hc)]
    exact strictAt_G0 hx hc
  by_cases h1 : 0 ≤ c0 (sh x)
  · have hc : 0 < c0 (sh x) := lt_of_le_of_ne h1 fun h =>
      hY (mem_Y_of_sh (mem_Y_of_c0_eq_zero (sh_mem_KS hx) h.symm))
    refine ⟨1, ?_, pos_zero_of_c0_pos (sh_mem_KS hx) hc⟩
    rw [g_of_Cone1 (mem_Cone0_of_pos (sh_mem_KS hx) hc)]
    exact (strictAt_G0 (sh_mem_KS hx) hc).R
  have hc : 0 < c0 (sh (sh x)) := by
    by_contra h2
    exact hY (mem_Y_of_le hx (le_of_lt (not_le.1 h0)) (le_of_lt (not_le.1 h1)) (not_lt.1 h2))
  refine ⟨2, ?_, pos_zero_of_c0_pos (sh_mem_KS (sh_mem_KS hx)) hc⟩
  rw [g_of_Cone2 (mem_Cone0_of_pos (sh_mem_KS (sh_mem_KS hx)) hc)]
  exact (strictAt_G0 (sh_mem_KS (sh_mem_KS hx)) hc).R.R

theorem StrictAt.not_max2 {p : P2} {j a b : Fin 3} (h : StrictAt p j) (hm : Max2 p a b) :
    False := by
  by_cases ha : a = j
  · subst ha
    exact (hm.2 a).2 (h b (Ne.symm hm.1))
  · exact (hm.2 j).1 (h a ha)

/-- Points of `|Σ_{ℂP²}|` with disjoint supports have different images. -/
theorem g_ne {x y : Pt} (hx : x ∈ KS) (hy : y ∈ KS) (hd : Disjoint (supp x) (supp y)) :
    g x ≠ g y := by
  by_cases hxY : x ∈ Y <;> by_cases hyY : y ∈ Y
  · rw [g_of_Y hxY, g_of_Y hyY]
    exact gY_ne hxY hyY hd
  · intro h
    obtain ⟨j, hj, -⟩ := strictAt_g hy hyY
    obtain ⟨a, b, hm⟩ := max2_gY hxY
    rw [← g_of_Y hxY, h] at hm
    exact hj.not_max2 hm
  · intro h
    obtain ⟨j, hj, -⟩ := strictAt_g hx hxY
    obtain ⟨a, b, hm⟩ := max2_gY hyY
    rw [← g_of_Y hyY, ← h] at hm
    exact hj.not_max2 hm
  · intro h
    obtain ⟨j, hj, hxj⟩ := strictAt_g hx hxY
    obtain ⟨k, hk, hyk⟩ := strictAt_g hy hyY
    by_cases hjk : j = k
    · subst hjk
      exact Finset.disjoint_left.1 hd (mem_supp.2 hxj.ne') (mem_supp.2 hyk.ne')
    · exact not_lt_and_lt (h ▸ hj k (Ne.symm hjk)) (hk j hjk)

/-- A continuous map `|Σ_{ℂP²}| → ℂP²` adapted to the decomposition of Kühnel and Banchoff; it
separates points with disjoint supports (`kuehnelBanchoffMap_ne`) and is not shown to be
injective. -/
def kuehnelBanchoffMap : C(cp2Nine.space, TauCeti.ComplexProjectiveSpace 2) where
  toFun x := (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization 2).symm (g x.1)
  continuous_toFun :=
    (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization 2).symm.continuous.comp
      (continuousOn_g.comp_continuous continuous_subtype_val fun x => x.2)

/-- `kuehnelBanchoffMap` sends points with disjoint supports to different points. -/
theorem kuehnelBanchoffMap_ne (x y : cp2Nine.space) (hd : Disjoint (supp x.1) (supp y.1)) :
    kuehnelBanchoffMap x ≠ kuehnelBanchoffMap y := fun h =>
  g_ne x.2 y.2 hd ((TauCeti.ComplexProjectiveSpace.homeomorphProjectivization 2).symm.injective h)

end TopComb.Embedding.KuehnelBanchoff
