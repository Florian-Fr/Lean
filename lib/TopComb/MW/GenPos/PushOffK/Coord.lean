module

public import TopComb.MW.GenPos.PushOff

@[expose] public section

/-!
# Dimension counts for the general push-off

Tools for `TopComb.MW.LinearFrame.pushOffStmt` (all `k`). Everything happens in barycentric
coordinates `V → ℝ` of a finite simplicial complex, where carriers are supports and joins are
convex combinations.

## Main results

* `TopComb.MW.PushOffK.dimLE_lineSet`: the lines joining two sets of dimensions `≤ a` and `≤ b` form a
  set of dimension `≤ a + b + 1`.
* `TopComb.MW.PushOffK.dimLE_slab`: vectors supported in `τ`, summing to one and constant on `σ ⊆ τ`,
  form a set of dimension `≤ #τ - #σ`.
* `TopComb.MW.PushOffK.dimLE_radial`: the radial projection from a face `ρ`
  (`TopComb.MW.PushOffK.radial`) does not raise dimension. In coordinates it is a projective map, and
  the image of an affine subspace is contained in an affine subspace of no larger dimension.
* `TopComb.MW.PushOffK.dimLE_joinFace`: the join of a face `ρ` with a set of dimension `≤ d` has
  dimension `≤ #ρ + d`.
-/

noncomputable section

open Set Module TopComb Finset

namespace TopComb.MW.PushOffK

/-! ### Lines joining two sets -/

section Lines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The lines joining `A` to `B`. -/
def lineSet (A B : Set E) : Set E :=
  ⋃ y ∈ A, ⋃ z ∈ B, (affineSpan ℝ {y, z} : Set E)

/-- The join of two affine subspaces has dimension at most the sum plus one. -/
theorem finrank_direction_sup_le (P Q : AffineSubspace ℝ E) :
    (finrank ℝ (P ⊔ Q).direction : ℤ) ≤ finrank ℝ P.direction + finrank ℝ Q.direction + 1 := by
  rcases (P : Set E).eq_empty_or_nonempty with he | ⟨y, hy⟩
  · rw [(AffineSubspace.coe_eq_bot_iff _).1 he, bot_sup_eq]
    omega
  rcases (Q : Set E).eq_empty_or_nonempty with he | ⟨z, hz⟩
  · rw [(AffineSubspace.coe_eq_bot_iff _).1 he, sup_bot_eq]
    omega
  rw [AffineSubspace.direction_sup hy hz]
  have h1 := Submodule.finrank_add_le_finrank_add_finrank
    (P.direction ⊔ Q.direction) (ℝ ∙ (z -ᵥ y))
  have h2 := Submodule.finrank_add_le_finrank_add_finrank P.direction Q.direction
  have h3 := finrank_span_le_card (R := ℝ) ({z -ᵥ y} : Set E)
  rw [Set.toFinset_singleton, Finset.card_singleton] at h3
  omega

/-- `dim (A ⋆ B) ≤ dim A + dim B + 1`. -/
theorem dimLE_lineSet {A B : Set E} {a b : ℤ} (hA : DimLE A a) (hB : DimLE B b) :
    DimLE (lineSet A B) (a + b + 1) := by
  obtain ⟨n, P, hAP, hP⟩ := hA
  obtain ⟨n', Q, hBQ, hQ⟩ := hB
  have hcov : lineSet A B ⊆ ⋃ k ∈ (univ : Set (Fin n × Fin n')),
      ((P k.1 ⊔ Q k.2 : AffineSubspace ℝ E) : Set E) := by
    intro x hx
    simp only [lineSet, mem_iUnion] at hx
    obtain ⟨y, hy, z, hz, hx⟩ := hx
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hAP hy)
    obtain ⟨l, hl⟩ := mem_iUnion.1 (hBQ hz)
    refine mem_iUnion₂.2 ⟨(k, l), mem_univ _, ?_⟩
    exact affineSpan_pair_le_of_mem_of_mem
      (IsConcreteLE.le_iff.1 (le_sup_left : P k ≤ P k ⊔ Q l) hk)
      (IsConcreteLE.le_iff.1 (le_sup_right : Q l ≤ P k ⊔ Q l) hl) hx
  refine (DimLE.biUnion finite_univ fun kl _ => dimLE_of_subset subset_rfl ?_).mono hcov le_rfl
  have := finrank_direction_sup_le (P kl.1) (Q kl.2)
  have := hP kl.1
  have := hQ kl.2
  omega

omit [FiniteDimensional ℝ E] in
theorem lineSet_mono {A A' B B' : Set E} (hA : A ⊆ A') (hB : B ⊆ B') :
    lineSet A B ⊆ lineSet A' B' := by
  intro x hx
  simp only [lineSet, mem_iUnion] at hx ⊢
  obtain ⟨y, hy, z, hz, hx⟩ := hx
  exact ⟨y, hA hy, z, hB hz, hx⟩

omit [FiniteDimensional ℝ E] in
/-- The segment `[y, z]` lies in the lines joining `A ∋ y` to `B ∋ z`. -/
theorem mem_lineSet {A B : Set E} {y z : E} (hy : y ∈ A) (hz : z ∈ B) (t : ℝ) :
    (1 - t) • y + t • z ∈ lineSet A B := by
  simp only [lineSet, mem_iUnion]
  refine ⟨y, hy, z, hz, ?_⟩
  have := AffineMap.lineMap_mem_affineSpan_pair (k := ℝ) t y z
  rwa [AffineMap.lineMap_apply_module] at this

omit [FiniteDimensional ℝ E] in
/-- If a point of the open cone from `c` on `b` lies in `Y`, then `c` lies on a line joining `b`
to `Y`. -/
theorem mem_lineSet_of_cone {B Y : Set E} {b y c : E} (hb : b ∈ B) (hy : y ∈ Y) {t : ℝ}
    (ht : t < 1) (h : t • b + (1 - t) • c = y) : c ∈ lineSet B Y := by
  have h1 : (1 - t) ≠ 0 := by linarith
  have hc : c = (1 - (1 - t)⁻¹) • b + (1 - t)⁻¹ • y := by
    rw [← h, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ h1, one_smul, ← add_assoc,
      ← add_smul]
    have : 1 - (1 - t)⁻¹ + (1 - t)⁻¹ * t = 0 := by field_simp; ring
    rw [this, zero_smul, zero_add]
  rw [hc]
  exact mem_lineSet hb hy _

end Lines

/-! ### Coordinates -/

section Coord

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `z` is supported in `ρ`. -/
def SuppIn (z : V → ℝ) (ρ : Finset V) : Prop := ∀ x, x ∉ ρ → z x = 0

/-- A set whose differences lie in a submodule `N` has dimension `≤ dim N`. -/
theorem dimLE_of_sub_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} (N : Submodule ℝ E) (hN : ∀ x ∈ S, ∀ y ∈ S, x - y ∈ N)
    {d : ℤ} (hd : (finrank ℝ N : ℤ) ≤ d) : DimLE S d := by
  refine dimLE_of_subset (subset_affineSpan ℝ S) ?_
  rw [direction_affineSpan]
  have hle : vectorSpan ℝ S ≤ N := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact hN x hx y hy
  have := Submodule.finrank_mono hle
  omega

omit [DecidableEq V] in
/-- A submodule of `V → ℝ` on which the restriction to `T` is injective has dimension `≤ #T`. -/
theorem finrank_le_of_restrict (N : Submodule ℝ (V → ℝ)) (T : Finset V)
    (h : ∀ z ∈ N, (∀ x ∈ T, z x = 0) → z = 0) : finrank ℝ N ≤ T.card := by
  let f : N →ₗ[ℝ] (T → ℝ) :=
    { toFun := fun z x => (z : V → ℝ) x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have := h z z.2 fun x hx => congrFun hz ⟨x, hx⟩
    exact Subtype.ext this
  have := LinearMap.finrank_le_finrank_of_injective hf
  simpa using this

/-- The submodule of vectors supported in `τ`, summing to zero, constant on `σ`. -/
def slabDir (τ σ : Finset V) : Submodule ℝ (V → ℝ) where
  carrier := {z | SuppIn z τ ∧ ∑ x, z x = 0 ∧ ∀ x ∈ σ, ∀ y ∈ σ, z x = z y}
  add_mem' := by
    rintro a b ⟨ha1, ha2, ha3⟩ ⟨hb1, hb2, hb3⟩
    refine ⟨fun x hx => by simp [ha1 x hx, hb1 x hx], ?_, fun x hx y hy => ?_⟩
    · simp [Finset.sum_add_distrib, ha2, hb2]
    · simp [ha3 x hx y hy, hb3 x hx y hy]
  zero_mem' := ⟨fun _ _ => rfl, by simp, fun _ _ _ _ => rfl⟩
  smul_mem' := by
    rintro c a ⟨ha1, ha2, ha3⟩
    refine ⟨fun x hx => by simp [ha1 x hx], ?_, fun x hx y hy => ?_⟩
    · simp [← Finset.mul_sum, ha2]
    · simp [ha3 x hx y hy]

theorem finrank_slabDir_le {τ σ : Finset V} (hστ : σ ⊆ τ) :
    finrank ℝ (slabDir τ σ) ≤ τ.card - σ.card := by
  have := finrank_le_of_restrict (slabDir τ σ) (τ \ σ) fun z ⟨h1, h2, h3⟩ h0 => by
    rcases σ.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · funext x
      by_cases hx : x ∈ τ
      · exact h0 x (by simpa using hx)
      · exact h1 x hx
    have hoff : ∀ x, x ∉ σ → z x = 0 := fun x hx => by
      by_cases hxτ : x ∈ τ
      · exact h0 x (Finset.mem_sdiff.2 ⟨hxτ, hx⟩)
      · exact h1 x hxτ
    have hsum : ∑ x, z x = σ.card * z v := by
      rw [← Finset.sum_subset (Finset.subset_univ σ) fun x _ hx => hoff x hx,
        Finset.sum_congr rfl fun x hx => h3 x hx v hv]
      simp
    have hc : σ.card ≠ 0 := Finset.card_ne_zero.2 ⟨v, hv⟩
    have hzv : z v = 0 := by
      rw [h2] at hsum
      rcases mul_eq_zero.1 hsum.symm with h | h
      · exact absurd (by exact_mod_cast h) hc
      · exact h
    funext x
    by_cases hx : x ∈ σ
    · rw [h3 x hx v hv, hzv]; rfl
    · exact hoff x hx
  rwa [Finset.card_sdiff_of_subset hστ] at this

/-- **Slabs.** Vectors supported in `τ`, summing to one, and constant on `σ ⊆ τ` form a set of
dimension `≤ #τ - #σ`. -/
theorem dimLE_slab {τ σ : Finset V} (hστ : σ ⊆ τ) {S : Set (V → ℝ)}
    (hS : ∀ z ∈ S, SuppIn z τ ∧ ∑ x, z x = 1 ∧ ∀ x ∈ σ, ∀ y ∈ σ, z x = z y) :
    DimLE S ((τ.card : ℤ) - σ.card) := by
  refine dimLE_of_sub_mem (slabDir τ σ) (fun a ha b hb => ?_) ?_
  · obtain ⟨ha1, ha2, ha3⟩ := hS a ha
    obtain ⟨hb1, hb2, hb3⟩ := hS b hb
    refine ⟨fun x hx => by simp [ha1 x hx, hb1 x hx], ?_, fun x hx y hy => ?_⟩
    · simp [Finset.sum_sub_distrib, ha2, hb2]
    · simp [ha3 x hx y hy, hb3 x hx y hy]
  · have h1 := finrank_slabDir_le hστ
    have h2 := Finset.card_le_card hστ
    omega

/-- The standard simplex on a face `ρ`. -/
def stdSimplex (ρ : Finset V) : Set (V → ℝ) := {a | SuppIn a ρ ∧ ∑ x, a x = 1}

theorem dimLE_stdSimplex {ρ : Finset V} (hρ : ρ.Nonempty) :
    DimLE (stdSimplex ρ) ((ρ.card : ℤ) - 1) := by
  obtain ⟨v, hv⟩ := hρ
  have := dimLE_slab (σ := {v}) (Finset.singleton_subset_iff.2 hv) (S := stdSimplex ρ)
    fun z hz => ⟨hz.1, hz.2, fun x hx y hy => by
      rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy]⟩
  simpa using this

/-! ### Radial projection from a face -/

/-- The **radial projection** from the face `ρ` of a set `Y`: the points `c`, off `ρ` and summing
to one, such that some point `(1 - λ) a + λ c` with `a` supported in `ρ` and `0 < λ ≤ 1` lies in
`Y`. -/
def radial (ρ : Finset V) (Y : Set (V → ℝ)) : Set (V → ℝ) :=
  {c | (∀ x ∈ ρ, c x = 0) ∧ ∑ x, c x = 1 ∧
    ∃ a, SuppIn a ρ ∧ ∃ t ∈ Ioc (0 : ℝ) 1, (1 - t) • a + t • c ∈ Y}

omit [DecidableEq V] in
theorem radial_mono {ρ : Finset V} {Y Y' : Set (V → ℝ)} (h : Y ⊆ Y') : radial ρ Y ⊆ radial ρ Y' :=
  fun _ ⟨h1, h2, a, ha, t, ht, hY⟩ => ⟨h1, h2, a, ha, t, ht, h hY⟩

omit [DecidableEq V] in
theorem radial_union {ρ : Finset V} {Y Y' : Set (V → ℝ)} :
    radial ρ (Y ∪ Y') = radial ρ Y ∪ radial ρ Y' := by
  ext c
  constructor
  · rintro ⟨h1, h2, a, ha, t, ht, hY | hY⟩
    · exact .inl ⟨h1, h2, a, ha, t, ht, hY⟩
    · exact .inr ⟨h1, h2, a, ha, t, ht, hY⟩
  · rintro (h | h)
    · exact radial_mono subset_union_left h
    · exact radial_mono subset_union_right h

/-- The coordinate projection killing the coordinates in `ρ`. -/
def killFace (ρ : Finset V) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun z x := if x ∈ ρ then 0 else z x
  map_add' a b := by funext x; by_cases hx : x ∈ ρ <;> simp [hx]
  map_smul' c a := by funext x; by_cases hx : x ∈ ρ <;> simp [hx]

/-- The radial projection of an affine subspace lies in a subspace of no larger dimension. -/
theorem dimLE_radial_affine (ρ : Finset V) (Q : AffineSubspace ℝ (V → ℝ)) :
    DimLE (radial ρ (Q : Set (V → ℝ))) (finrank ℝ Q.direction) := by
  set W := Submodule.span ℝ (killFace ρ '' (Q : Set (V → ℝ)))
  have hsub : radial ρ (Q : Set (V → ℝ)) ⊆ {c | c ∈ W ∧ ∑ x, c x = 1} := by
    rintro c ⟨h1, h2, a, ha, t, ht, hY⟩
    refine ⟨?_, h2⟩
    have hka : killFace ρ a = 0 := by
      funext x
      by_cases hx : x ∈ ρ
      · simp [killFace, hx]
      · simp [killFace, hx, ha x hx]
    have hkc : killFace ρ c = c := by
      funext x
      by_cases hx : x ∈ ρ
      · simp [killFace, hx, h1 x hx]
      · simp [killFace, hx]
    have hk : killFace ρ ((1 - t) • a + t • c) = t • c := by
      rw [map_add, map_smul, map_smul, hka, hkc, smul_zero, zero_add]
    have hmem : t • c ∈ W := hk ▸ Submodule.subset_span ⟨_, hY, rfl⟩
    have := W.smul_mem t⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul] at this
  rcases ({c | c ∈ W ∧ ∑ x, c x = 1} : Set (V → ℝ)).eq_empty_or_nonempty with he | ⟨c₀, hc₀W, hc₀⟩
  · rw [he] at hsub
    exact (dimLE_empty _).mono hsub le_rfl
  -- the linear functional `∑`
  let s : (V → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun z => ∑ x, z x
      map_add' := fun a b => by simp [Finset.sum_add_distrib]
      map_smul' := fun c a => by simp [Finset.mul_sum] }
  refine dimLE_of_sub_mem (W ⊓ LinearMap.ker s) (fun a ha b hb => ?_) ?_ |>.mono hsub le_rfl
  · obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    refine ⟨W.sub_mem ha1 hb1, ?_⟩
    simp [s, Finset.sum_sub_distrib, ha2, hb2]
  -- `W` has dimension `≤ dim Q + 1`, and `W ⊓ ker s` is a proper subspace of `W`
  have hQne : (Q : Set (V → ℝ)).Nonempty := by
    by_contra hQ
    rw [Set.not_nonempty_iff_eq_empty] at hQ
    have : W = ⊥ := by simp [W, hQ]
    rw [this] at hc₀W
    rw [(Submodule.mem_bot ℝ).1 hc₀W] at hc₀
    simp at hc₀
  obtain ⟨q₀, hq₀⟩ := hQne
  have hW : W ≤ (ℝ ∙ killFace ρ q₀) ⊔ Q.direction.map (killFace ρ) := by
    rw [Submodule.span_le]
    rintro _ ⟨q, hq, rfl⟩
    have : killFace ρ q = killFace ρ q₀ + killFace ρ (q - q₀) := by
      rw [map_sub]; abel
    rw [SetLike.mem_coe, this]
    exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _)
      (Submodule.mem_map_of_mem (AffineSubspace.vsub_mem_direction hq hq₀))
  have h1 : finrank ℝ W ≤ 1 + finrank ℝ Q.direction := by
    have := Submodule.finrank_mono hW
    have h2 := Submodule.finrank_add_le_finrank_add_finrank (ℝ ∙ killFace ρ q₀)
      (Q.direction.map (killFace ρ))
    have h3 := finrank_span_le_card (R := ℝ) ({killFace ρ q₀} : Set (V → ℝ))
    rw [Set.toFinset_singleton, Finset.card_singleton] at h3
    have h4 := Submodule.finrank_map_le (killFace ρ) Q.direction
    omega
  have hlt : W ⊓ LinearMap.ker s < W := by
    refine lt_of_le_of_ne inf_le_left fun h => ?_
    have : c₀ ∈ W ⊓ LinearMap.ker s := by rw [h]; exact hc₀W
    have := this.2
    simp [s, hc₀] at this
  have := Submodule.finrank_lt_finrank_of_lt hlt
  omega

/-- **Radial projection does not raise dimension.** -/
theorem dimLE_radial (ρ : Finset V) {Y : Set (V → ℝ)} {d : ℤ} (hY : DimLE Y d) :
    DimLE (radial ρ Y) d := by
  obtain ⟨n, Q, hYQ, hQ⟩ := hY
  have hsub : radial ρ Y ⊆ ⋃ i ∈ (univ : Set (Fin n)), radial ρ (Q i : Set (V → ℝ)) := by
    rintro c ⟨h1, h2, a, ha, t, ht, hY⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hYQ hY)
    exact mem_iUnion₂.2 ⟨i, mem_univ _, h1, h2, a, ha, t, ht, hi⟩
  exact (DimLE.biUnion finite_univ fun i _ =>
    (dimLE_radial_affine ρ (Q i)).mono subset_rfl (hQ i)).mono hsub le_rfl

/-! ### Joins with a face -/

/-- The **join** of the face `ρ` (its standard simplex) with a set `C`. -/
def joinFace (ρ : Finset V) (C : Set (V → ℝ)) : Set (V → ℝ) :=
  {p | ∃ a ∈ stdSimplex ρ, ∃ c ∈ C, ∃ t ∈ Icc (0 : ℝ) 1, p = (1 - t) • a + t • c}

theorem dimLE_joinFace {ρ : Finset V} (hρ : ρ.Nonempty) {C : Set (V → ℝ)} {d : ℤ}
    (hC : DimLE C d) : DimLE (joinFace ρ C) (ρ.card + d) := by
  have h := dimLE_lineSet (dimLE_stdSimplex hρ) hC
  refine h.mono ?_ (by omega)
  rintro _ ⟨a, ha, c, hc, t, -, rfl⟩
  exact mem_lineSet ha hc t

omit [DecidableEq V] in
theorem joinFace_mono {ρ : Finset V} {C C' : Set (V → ℝ)} (h : C ⊆ C') :
    joinFace ρ C ⊆ joinFace ρ C' :=
  fun _ ⟨a, ha, c, hc, t, ht, hp⟩ => ⟨a, ha, c, h hc, t, ht, hp⟩

end Coord

end TopComb.MW.PushOffK
