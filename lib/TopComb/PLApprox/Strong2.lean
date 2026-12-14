module

public import TopComb.PLApprox.Approx
public import TopComb.PLTop.Codim
public import Mathlib.Algebra.Order.Archimedean.Real.Hom

@[expose] public section

/-!
# Pairwise strong general position of generic interpolations

`IsStrongGP2 K f` is the `m = 2` clause of `IsStrongGP K f` (`PL/StrongGP.lean`): for faces
`ρ₀, ρ₁` of `K`, the pairs of distinct points `zⱼ ∈ ρⱼ` with `f z₀ = f z₁` lie in finitely many
affine subspaces of dimension `≤ dim ρ₀ + dim ρ₁ - d`. `IsStrongGP.isStrongGP2` is the trivial
direction. `isStrongGP2_interp`: generic interpolations (`Y ∈ Gen N d r m`, `r ≥ 2`) satisfy it, so
`plApprox_isGP_strongGP2` approximates continuous maps by maps with `IsGP` and `IsStrongGP2`.

Proof. Fix the carriers `A`, `B` of `z₀`, `z₁` (finitely many choices). The barycentric
coordinates `(ψ(z₀)|_A, ψ(z₁)|_B)` satisfy the linear conditions `∑_A λ Ŷ = ∑_B μ Ŷ` and
`∑ λ = 1`, so the pairs with these carriers lie in an affine image of the solution space.
* If `#(A ∪ B) ≤ d + 1`, the lifted values `Ŷ` on `A ∪ B` are independent (`Gen`), so `λ = μ` and
  `z₀ = z₁`: no such pairs.
* Otherwise `Ŷ(A ∪ B)` spans `ℝ^{d+1}` and the conditions have rank `d + 2`: the solution space
  has dimension `#A + #B - d - 2 ≤ dim ρ₀ + dim ρ₁ - d`.
-/

noncomputable section

open Finset Module

namespace TopComb

variable {N d : ℕ}

/-- **Pairwise strong general position**: the `m = 2` clause of `IsStrongGP`. -/
def IsStrongGP2 (K : Cx N) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) : Prop :=
  ∀ ρ : Fin 2 → Finset (Fin (N + 1)), (∀ j, ρ j ∈ K.faces) →
    DimLE (coinSet f ρ) (∑ j, ((#(ρ j) : ℤ) - 1) - (((2 : ℕ) : ℤ) - 1) * d)

theorem IsStrongGP.isStrongGP2 {K : Cx N} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (h : IsStrongGP K f) : IsStrongGP2 K f :=
  fun ρ hρ => h 2 ρ le_rfl hρ

namespace PLApprox

variable {r m : ℕ}

/-- Generic lifted values are independent on sets of at most `d + 1` lattice points. -/
theorem hatY_indep (hr : 2 ≤ r) {Y : (Fin N → ℤ) → Fin d → ℝ} (hY : Y ∈ Gen N d r m)
    {C : Finset (Fin N → ℤ)} (hC : C ⊆ Lat N m) (hcard : #C ≤ d + 1) (c : (Fin N → ℤ) → ℝ)
    (h : ∑ b ∈ C, c b • hatY Y b = 0) : ∀ b ∈ C, c b = 0 := by
  classical
  let i₀ : Fin r := ⟨0, by omega⟩
  let D : Fin r → Finset (Fin N → ℤ) := fun i => if i = i₀ then C else ∅
  have hD : Adm d m D := by
    refine ⟨fun i => ?_, fun i j hij => ?_, fun i => ?_, ?_⟩
    · by_cases hi : i = i₀ <;> simp [D, hi, hC]
    · by_cases hi : i = i₀
      · have hj : j ≠ i₀ := fun hj => hij (hi.trans hj.symm)
        simp [D, hj]
      · simp [D, hi]
    · by_cases hi : i = i₀ <;> simp [D, hi, hcard]
    · have : ∑ i, #(D i) = #C := by
        simp only [D, apply_ite card, card_empty]
        rw [sum_ite_eq']
        simp
      rw [this]
      exact hcard.trans (Nat.le_mul_of_pos_left (d + 1) (by omega))
  have := (hY D hD).eq_zero (fun _ => c) 0 fun i => by
    by_cases hi : i = i₀
    · simp only [D, hi, ite_true]; exact h
    · simp [D, hi]
  intro b hb
  exact this i₀ b (by simp [D, hb])

theorem ψ_eq_zero_of_not_mem {x : Fin (N + 1) → ℝ} {b : Fin N → ℤ} (hb : b ∈ Lat N m)
    (hc : b ∉ carrierL m x) : ψ m b x = 0 :=
  le_antisymm (not_lt.1 fun h => hc (mem_filter.2 ⟨hb, h⟩)) (ψ_nonneg m b x)

/-- Sums of `ψ • F` over any lattice set containing the carrier. -/
theorem sum_superset_carrierL {M : Type*} [AddCommGroup M] [Module ℝ M] {x : Fin (N + 1) → ℝ}
    {S : Finset (Fin N → ℤ)} (h1 : carrierL m x ⊆ S) (h2 : S ⊆ Lat N m) (F : (Fin N → ℤ) → M) :
    ∑ b ∈ S, ψ m b x • F b = ∑ b ∈ Lat N m, ψ m b x • F b :=
  sum_subset h2 fun b hb hbS => by
    rw [ψ_eq_zero_of_not_mem hb fun h => hbS (h1 h), zero_smul]

theorem carrierL_subset_Lat (x : Fin (N + 1) → ℝ) : carrierL m x ⊆ Lat N m :=
  filter_subset _ _

/-- **Small carriers.** If `x, x'` have equal images and `#(A ∪ B) ≤ d + 1` for their carriers,
then `x = x'`. -/
theorem eq_of_card_union_le (hm : 0 < m) (hr : 2 ≤ r) {Y : (Fin N → ℤ) → Fin d → ℝ}
    (hY : Y ∈ Gen N d r m) {x x' : Fin (N + 1) → ℝ} (hx : x ∈ Simplex N) (hx' : x' ∈ Simplex N)
    (hxx : interp m Y x = interp m Y x')
    (hcard : #(carrierL m x ∪ carrierL m x') ≤ d + 1) : x = x' := by
  classical
  set S := carrierL m x ∪ carrierL m x'
  have hSL : S ⊆ Lat N m := union_subset (carrierL_subset_Lat x) (carrierL_subset_Lat x')
  have hlift : ∀ y ∈ Simplex N, carrierL m y ⊆ S →
      ∑ b ∈ S, ψ m b y • hatY Y b = liftw (interp m Y y) 1 := fun y hy h1 => by
    rw [sum_superset_carrierL h1 hSL, ← sum_carrierL, sum_carrierL_hatY Y hy]
  have h0 : ∑ b ∈ S, (ψ m b x - ψ m b x') • hatY Y b = 0 := by
    simp only [sub_smul, sum_sub_distrib]
    rw [hlift x hx subset_union_left, hlift x' hx' subset_union_right, hxx, sub_self]
  have hz := hatY_indep hr hY hSL hcard _ h0
  have hψ : ∀ b ∈ Lat N m, ψ m b x = ψ m b x' := fun b hb => by
    by_cases hbS : b ∈ S
    · exact sub_eq_zero.1 (hz b hbS)
    · rw [ψ_eq_zero_of_not_mem hb fun h => hbS (subset_union_left h),
        ψ_eq_zero_of_not_mem hb fun h => hbS (subset_union_right h)]
  rw [← sum_ψ_smul_pt hm hx, ← sum_ψ_smul_pt hm hx']
  exact sum_congr rfl fun b hb => by rw [hψ b hb]


/-! ### The solution space for fixed carriers -/

section Pairs

variable (m) (A B : Finset (Fin N → ℤ))

/-- Barycentric coordinates on the carriers `A` and `B`. -/
abbrev Par := (↥A → ℝ) × (↥B → ℝ)

/-- The pair of points with given barycentric coordinates. -/
def linPt : Par A B →ₗ[ℝ] (Fin 2 → Fin (N + 1) → ℝ) where
  toFun q := ![∑ a, q.1 a • pt m a, ∑ b, q.2 b • pt m b]
  map_add' q q' := by
    funext j; fin_cases j <;> simp [add_smul, sum_add_distrib]
  map_smul' c q := by
    funext j; fin_cases j <;> simp [smul_sum, smul_smul]

/-- The coincidence conditions: `∑_A λ Ŷ - ∑_B μ Ŷ` and `∑ λ`. -/
def conMap (Y : (Fin N → ℤ) → Fin d → ℝ) : Par A B →ₗ[ℝ] (Fin (d + 1) → ℝ) × ℝ where
  toFun q := (∑ a, q.1 a • hatY Y a - ∑ b, q.2 b • hatY Y b, ∑ a, q.1 a)
  map_add' q q' := by
    ext <;> simp [add_smul, sum_add_distrib, sub_add_sub_comm]
  map_smul' c q := by
    ext <;> simp [mul_sum, mul_assoc, mul_sub]

/-- The barycentric coordinates of a pair of points. -/
def crd (z : Fin 2 → Fin (N + 1) → ℝ) : Par A B :=
  (fun a => ψ m a (z 0), fun b => ψ m b (z 1))

variable {m A B}

theorem sum_coe_carrierL {M : Type*} [AddCommGroup M] [Module ℝ M] (hm : 0 < m)
    {x : Fin (N + 1) → ℝ} (hA : carrierL m x = A) (F : (Fin N → ℤ) → M) :
    ∑ a : ↥A, ψ m a x • F a = ∑ b ∈ Lat N m, ψ m b x • F b := by
  have := hm
  rw [sum_coe_sort A (fun a => ψ m a x • F a), ← hA, sum_carrierL]

theorem linPt_crd (hm : 0 < m) {z : Fin 2 → Fin (N + 1) → ℝ} (hz : ∀ j, z j ∈ Simplex N)
    (hA : carrierL m (z 0) = A) (hB : carrierL m (z 1) = B) : linPt m A B (crd m A B z) = z := by
  have h0 : ∑ a : ↥A, ψ m a (z 0) • pt m a = z 0 := by
    rw [sum_coe_carrierL hm hA, sum_ψ_smul_pt hm (hz 0)]
  have h1 : ∑ b : ↥B, ψ m b (z 1) • pt m b = z 1 := by
    rw [sum_coe_carrierL hm hB, sum_ψ_smul_pt hm (hz 1)]
  funext j
  fin_cases j
  · simpa [linPt, crd] using h0
  · simpa [linPt, crd] using h1

theorem conMap_crd (hm : 0 < m) {Y : (Fin N → ℤ) → Fin d → ℝ} {z : Fin 2 → Fin (N + 1) → ℝ}
    (hz : ∀ j, z j ∈ Simplex N) (hzz : interp m Y (z 0) = interp m Y (z 1))
    (hA : carrierL m (z 0) = A) (hB : carrierL m (z 1) = B) :
    conMap A B Y (crd m A B z) = (0, 1) := by
  simp only [conMap, crd, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 := sum_coe_carrierL hm hA (fun _ => (1 : ℝ))
  simp only [smul_eq_mul, mul_one] at h1
  rw [sum_coe_carrierL hm hA, sum_coe_carrierL hm hB, ← sum_carrierL, ← sum_carrierL (x := z 1),
    sum_carrierL_hatY Y (hz 0), sum_carrierL_hatY Y (hz 1), hzz, sub_self, h1, sum_ψ (hz 0)]

/-- If `Ŷ(A ∪ B)` contains `d + 1` lattice points and `(0, 1)` is a value, the conditions have full
rank. -/
theorem range_conMap (hr : 2 ≤ r) {Y : (Fin N → ℤ) → Fin d → ℝ} (hY : Y ∈ Gen N d r m)
    (hAB : A ∪ B ⊆ Lat N m) (hcard : d + 1 ≤ #(A ∪ B))
    (h01 : ((0 : Fin (d + 1) → ℝ), (1 : ℝ)) ∈ LinearMap.range (conMap A B Y)) :
    LinearMap.range (conMap A B Y) = ⊤ := by
  classical
  set F := LinearMap.range (conMap A B Y)
  have hcol : ∀ c ∈ A ∪ B, hatY Y c ∈ F.map (LinearMap.fst ℝ _ ℝ) := by
    intro c hc
    rw [Submodule.mem_map]
    by_cases hcA : c ∈ A
    · refine ⟨conMap A B Y (Pi.single ⟨c, hcA⟩ 1, 0), LinearMap.mem_range_self _ _, ?_⟩
      simp [conMap, Pi.single_apply, ite_smul]
    · have hcB : c ∈ B := (mem_union.1 hc).resolve_left hcA
      refine ⟨conMap A B Y (0, Pi.single ⟨c, hcB⟩ (-1)), LinearMap.mem_range_self _ _, ?_⟩
      simp [conMap, Pi.single_apply, ite_smul]
  obtain ⟨C, hCAB, hC⟩ := exists_subset_card_eq hcard
  have hli : LinearIndependent ℝ fun c : ↥C => hatY Y c := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := hatY_indep hr hY (hCAB.trans hAB) hC.le
      (fun b => if h : b ∈ C then g ⟨b, h⟩ else 0) (by
        rw [← hg, ← sum_coe_sort C]
        exact sum_congr rfl fun b _ => by simp [b.2])
      i i.2
    simpa using this
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp [hC])
  have htop : F.map (LinearMap.fst ℝ _ ℝ) = ⊤ := by
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    exact hcol c (hCAB c.2)
  rw [eq_top_iff]
  rintro ⟨v, s⟩ -
  obtain ⟨p, hp, hpv⟩ := (Submodule.mem_map).1 (htop ▸ Submodule.mem_top (x := v))
  have : (v, s) = p + (s - p.2) • ((0 : Fin (d + 1) → ℝ), (1 : ℝ)) := by
    ext <;> simp [← hpv]
  rw [this]
  exact F.add_mem hp (F.smul_mem _ h01)

end Pairs

/-- **Fixed carriers.** The coincident pairs with carriers `A`, `B` lie in one affine subspace of
dimension `≤ dim ρ₀ + dim ρ₁ - d`. -/
theorem dimLE_piece (hm : 0 < m) (hr : 2 ≤ r) {Y : (Fin N → ℤ) → Fin d → ℝ}
    (hY : Y ∈ Gen N d r m) (ρ : Fin 2 → Finset (Fin (N + 1))) (A B : Finset (Fin N → ℤ)) :
    DimLE {z | z ∈ coinSet (interp m Y) ρ ∧ carrierL m (z 0) = A ∧ carrierL m (z 1) = B}
      (∑ j, ((#(ρ j) : ℤ) - 1) - (((2 : ℕ) : ℤ) - 1) * d) := by
  classical
  rcases Set.eq_empty_or_nonempty
      {z | z ∈ coinSet (interp m Y) ρ ∧ carrierL m (z 0) = A ∧ carrierL m (z 1) = B} with
    he | ⟨z₀, ⟨hface, hinj, hcoin⟩, hA, hB⟩
  · rw [he]; exact dimLE_empty _
  have hS : ∀ j, z₀ j ∈ Simplex N := fun j => (hface j).1
  have hAB : A ∪ B ⊆ Lat N m :=
    hA ▸ hB ▸ union_subset (carrierL_subset_Lat _) (carrierL_subset_Lat _)
  by_cases hsmall : #(A ∪ B) ≤ d + 1
  · exfalso
    have := eq_of_card_union_le hm hr hY (hS 0) (hS 1) (hcoin 0 1) (by rw [hA, hB]; exact hsmall)
    exact absurd (hinj this) (by decide)
  have hrange := range_conMap hr hY hAB (by omega) ⟨_, conMap_crd hm hS (hcoin 0 1) hA hB⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker (conMap A B Y)
  have hr2 : finrank ℝ (LinearMap.range (conMap A B Y)) = d + 2 := by
    rw [hrange, finrank_top]
    simp
  have hq : finrank ℝ (Par A B) = #A + #B := by simp [Par]
  refine dimLE_of_subset
    (P := AffineSubspace.mk' z₀ ((LinearMap.ker (conMap A B Y)).map (linPt m A B))) ?_ ?_
  · rintro z ⟨⟨hzf, -, hzc⟩, hzA, hzB⟩
    have hzS : ∀ j, z j ∈ Simplex N := fun j => (hzf j).1
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
    refine ⟨crd m A B z - crd m A B z₀, ?_, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, conMap_crd hm hzS (hzc 0 1) hzA hzB,
        conMap_crd hm hS (hcoin 0 1) hA hB, sub_self]
    · rw [map_sub, linPt_crd hm hzS hzA hzB, linPt_crd hm hS hA hB]
  · rw [AffineSubspace.direction_mk']
    have h1 := Submodule.finrank_map_le (linPt m A B) (LinearMap.ker (conMap A B Y))
    have hA' := card_carrierL_le hm (hface 0)
    have hB' := card_carrierL_le hm (hface 1)
    rw [hA] at hA'
    rw [hB] at hB'
    simp only [Fin.sum_univ_two]
    push_cast
    omega

/-- **Generic interpolations are pairwise strongly in general position.** -/
theorem isStrongGP2_interp (hm : 0 < m) (hr : 2 ≤ r) (K : Cx N) {Y : (Fin N → ℤ) → Fin d → ℝ}
    (hY : Y ∈ Gen N d r m) : IsStrongGP2 K (interp m Y) := by
  classical
  intro ρ _
  refine (DimLE.biUnion ((Lat N m).powerset ×ˢ (Lat N m).powerset).finite_toSet
    fun p _ => dimLE_piece hm hr hY ρ p.1 p.2).mono ?_ le_rfl
  intro z hz
  simp only [Set.mem_iUnion]
  exact ⟨(carrierL m (z 0), carrierL m (z 1)), by simp [carrierL_subset_Lat], hz, rfl, rfl⟩

end PLApprox

/-- **General-position approximation, pairwise strong form** (`PLApproxStatement` with `IsStrongGP`
weakened to its `m = 2` clause `IsStrongGP2`). -/
theorem plApprox_isGP_strongGP2 (r d : ℕ) :
    ∀ dd : Fin r → ℕ, 2 ≤ r → (∀ i, dd i ≤ d) →
      ∀ (N : ℕ) (K : Cx N) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ), ContinuousOn f K.space →
        ∀ ε : ℝ, 0 < ε → ∃ g : (Fin (N + 1) → ℝ) → Fin d → ℝ,
          IsGP K dd g ∧ IsStrongGP2 K g ∧ ∀ x ∈ K.space, ‖g x - f x‖ < ε := by
  intro dd hr hdd N K f hf ε hε
  obtain ⟨m, hm, Y, hY, happrox⟩ := PLApprox.exists_generic_interp (r := r) (by omega) K hf hε
  exact ⟨PLApprox.interp m Y, PLApprox.isGP_interp hm hr hdd K hY,
    PLApprox.isStrongGP2_interp hm hr K hY, happrox⟩

end TopComb

end
