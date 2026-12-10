module

public import AdmissiblePrescribable.PLTop.Extend

@[expose] public section

/-!
# Homotopies, difference cochains, and localization

[paper, proof of Lemma 5.1, Step 3] compares `φ_f` and `φ_g` through a homotopy `H : f ≃ g`.
The product homotopy `H^{×r}` avoids the diagonal on the codimension-two skeleton of
`Π = Π_r^{d₁,…,d_r}(K)`. Then tom Dieck [tD87, Lem. II.3.14] gives `φ_f - φ_g = δ d(f, H, g)` for
the equivariant difference cochain `d(f, H, g)`. By [MW14, Lem. 41(b)] its value on a
codimension-one cell `τ` is the intersection number `H^{×r}(I × τ) · D_r(ℝ^d)`
[paper, (eq:d(tau))]. This statement, in a form that counts crossings, is
`DifferenceCochainInput` (`PLTop/Crossing.lean`; proved: `differenceCochainInput`).

`homInterPts H τ` is the set of coincidences of `H^{×r}` on `I × τ`.

`homInterPts_eq_empty_of_support` is the localization argument of [paper, Step 3, first
paragraph]. Suppose the homotopy moves points only into a region `U ∪ ⋃ⱼ Oⱼ`. Suppose also that
the preimage of `U` lies in `K_{≥μ₁} ∪ ⋯ ∪ K_{≥μ_r}` (property (b)) and the preimage of
`Oⱼ ∖ U` lies in `K_{≥μⱼ}` (property (c)). Then `H^{×r}` misses the diagonal on `I × τ` for
every cell `τ` of dimension `< (r-1)d` outside the orbit of `μ`.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

variable {r N d : ℕ}

/-- The coincidences of the homotopy `H` on `I × σ`: pairs `(t, x)` with `t ∈ [0, 1]` and
`x ∈ interPts (H t) σ`. -/
def homInterPts (H : ℝ → (Fin (N + 1) → ℝ) → Fin d → ℝ) (σ : Fin r → Finset (Fin (N + 1))) :
    Set (ℝ × (Fin r → Fin (N + 1) → ℝ)) :=
  {p | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ interPts (H p.1) σ}

/-- `H` is a homotopy on `|K|` from `f` to `g`. -/
def IsHomotopyOn (K : Cx N) (H : ℝ → (Fin (N + 1) → ℝ) → Fin d → ℝ)
    (f g : (Fin (N + 1) → ℝ) → Fin d → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × (Fin (N + 1) → ℝ) => H p.1 p.2) (Set.Icc 0 1 ×ˢ K.space) ∧
    Set.EqOn (H 0) f K.space ∧ Set.EqOn (H 1) g K.space

/-- **Slot argument for a codimension-one cell** [paper, proof of Lemma 5.1, Step 3]. Let `x` be a
coincidence on a cell `τ` of dimension `< (r-1)d`, every point of which lies in one of the cones
`K_{≥μⱼ}` of a cell `μ` of dimension `(r-1)d - 1`. Then `τ` is in the orbit of `μ`. -/
theorem exists_tupAct_eq_of_forall_mem_upCone {K : Cx N} {dd : Fin r → ℕ}
    {h : (Fin (N + 1) → ℝ) → Fin d → ℝ} {μ τ : Fin r → Finset (Fin (N + 1))}
    (hμ : IsCell K dd ((r - 1) * d - 1) μ) (hτ : IsPiCell K dd τ)
    (hdim : prodDim τ + 1 ≤ (r - 1) * d) {x : Fin r → Fin (N + 1) → ℝ} (hx : x ∈ interPts h τ)
    (hslot : ∀ k, ∃ j, x k ∈ upCone (μ j)) : ∃ π : Equiv.Perm (Fin r), tupAct π μ = τ := by
  choose j hj using hslot
  have hjinj : Function.Injective j := by
    refine slot_injective hτ.2.1 hx j fun k l hkl => ?_
    obtain ⟨a, ha⟩ := hμ.1.nonempty (j k)
    refine Finset.not_disjoint_iff.2 ⟨a, (hj k).2 ha, ?_⟩
    exact (hj l).2 (hkl ▸ ha)
  have hjbij : Function.Bijective j := Finite.injective_iff_bijective.1 hjinj
  have hsub : ∀ k, μ (j k) ⊆ τ k := fun k => (hj k).2.trans (hx.1 k).2
  have hle : ∀ k ∈ (univ : Finset (Fin r)), dims μ (j k) ≤ dims τ k := fun k _ =>
    Nat.sub_le_sub_right (Finset.card_le_card (hsub k)) 1
  have hsumμ : ∑ k, dims μ (j k) = prodDim μ :=
    Equiv.sum_comp (Equiv.ofBijective j hjbij) (dims μ)
  have hsum : ∑ k, dims μ (j k) = ∑ k, dims τ k := by
    have h1 : ∑ k, dims μ (j k) ≤ ∑ k, dims τ k := Finset.sum_le_sum hle
    have h2 : prodDim τ = ∑ k, dims τ k := rfl
    have h3 := hμ.2
    omega
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 hsum
  have hτeq : ∀ k, μ (j k) = τ k := by
    intro k
    refine Finset.eq_of_subset_of_card_le (hsub k) ?_
    have h1 := heq k (Finset.mem_univ k)
    have h2 := (hμ.1.nonempty (j k)).card_pos
    unfold dims at h1
    omega
  refine ⟨(Equiv.ofBijective j hjbij).symm, funext fun k => ?_⟩
  rw [tupAct_apply, Equiv.symm_symm, Equiv.ofBijective_apply, hτeq]

/-- **Localization** [paper, proof of Lemma 5.1, Step 3]. Let `μ` be a cell of dimension
`(r-1)d - 1`, and let `H` be a homotopy starting at a general-position map `f`. Assume:
* (b) a point of `|K|` sent into `U` at some time lies in `K_{≥μⱼ}` for some `j`;
* (c) a point of `|K|` sent into `Oⱼ ∖ U` at some time lies in `K_{≥μⱼ}`;
* points sent outside `U ∪ ⋃ⱼ Oⱼ` are not moved.

Then `H^{×r}` misses the diagonal on `I × τ` for every cell `τ` of dimension `< (r-1)d` that is
not in the orbit of `μ`. -/
theorem homInterPts_eq_empty_of_support {K : Cx N} {dd : Fin r → ℕ} (hr : 2 ≤ r)
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : IsGP K dd f)
    {H : ℝ → (Fin (N + 1) → ℝ) → Fin d → ℝ} {μ : Fin r → Finset (Fin (N + 1))}
    (hμ : IsCell K dd ((r - 1) * d - 1) μ) (U : Set (Fin d → ℝ)) (O : Fin r → Set (Fin d → ℝ))
    (hU : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ K.space, H t p ∈ U → ∃ j, p ∈ upCone (μ j))
    (hO : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ K.space, ∀ j, H t p ∈ O j → H t p ∉ U →
      p ∈ upCone (μ j))
    (hrest : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ K.space, H t p ∉ U → (∀ j, H t p ∉ O j) →
      H t p = f p)
    {τ : Fin r → Finset (Fin (N + 1))} (hτ : IsPiCell K dd τ)
    (hdim : prodDim τ + 1 ≤ (r - 1) * d) (horb : ∀ π : Equiv.Perm (Fin r), tupAct π μ ≠ τ) :
    homInterPts H τ = ∅ := by
  ext ⟨t, x⟩
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨ht, hx⟩
  have hxK : ∀ k, x k ∈ K.space := fun k => face_subset_space (hτ.1 k) (hx.1 k)
  have hr0 : 0 < r := by omega
  have hz : ∀ k, H t (x k) = H t (x ⟨0, hr0⟩) := fun k => hx.2 k _
  by_cases hzU : H t (x ⟨0, hr0⟩) ∈ U
  · -- every point lies in one of the cones over the `μ j`: a slot argument
    obtain ⟨π, hπ⟩ := exists_tupAct_eq_of_forall_mem_upCone hμ hτ hdim hx
      fun k => hU t ht (x k) (hxK k) (by rw [hz k]; exact hzU)
    exact horb π hπ
  · by_cases hzO : ∃ j, H t (x ⟨0, hr0⟩) ∈ O j
    · -- all points lie in the cone over a single `μ j`
      obtain ⟨j, hjO⟩ := hzO
      have hcone : ∀ k, x k ∈ upCone (μ j) := fun k =>
        hO t ht (x k) (hxK k) j (by rw [hz k]; exact hjO) (by rw [hz k]; exact hzU)
      have h01 : (⟨0, hr0⟩ : Fin r) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      obtain ⟨a, ha⟩ := hμ.1.nonempty j
      exact Finset.disjoint_left.1 (disjoint_supp_of_mem_interPts hτ.2.1 hx h01)
        ((hcone _).2 ha) ((hcone _).2 ha)
    · -- `H t` agrees with `f` at all points, so `x` is a coincidence of `f`
      push Not at hzO
      have hfx : ∀ k, H t (x k) = f (x k) := fun k =>
        hrest t ht (x k) (hxK k) (by rw [hz k]; exact hzU) (fun j => by rw [hz k]; exact hzO j)
      have hxf : x ∈ interPts f τ := ⟨hx.1, fun k l => by rw [← hfx k, ← hfx l]; exact hx.2 k l⟩
      rw [hf.2.2.1 τ hτ (by omega)] at hxf
      exact hxf

end AdmissiblePrescribable

end
