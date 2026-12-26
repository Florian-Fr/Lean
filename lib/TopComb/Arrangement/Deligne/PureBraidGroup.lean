module

public import TauCeti.GroupTheory.Perm.Coxeter
public import TopComb.Arrangement.Deligne.ArtinGroup
public import TopComb.Arrangement.Deligne.Configuration
public import TopComb.Arrangement.Deligne.Isometry

/-!
# The pure braid group is the fundamental group of the ordered configuration space

The regions of the braid arrangement in `ℝ ^ n` correspond to the permutations of `n` elements, and
the number of the hyperplanes that separate two regions is the number of the inversions of the
quotient of the permutations, which is its length for the Coxeter system of the adjacent
transpositions. So the groupoid of galleries of the braid arrangement is the one of this Coxeter
system. Together with Deligne's theorem, this gives the theorem of E. Artin, R. Fox and L. Neuwirth
for the ordered configurations: the fundamental group of the space of the ordered configurations of
`n` points of the plane is the pure braid group, the kernel of the homomorphism from the group with
Artin's presentation to the symmetric group.

## Main results

* `AffineArrangement.permRegionEquiv`: the regions of the braid arrangement are the permutations;
* `AffineArrangement.d_permRegion`: this is an isometry for the length of the Coxeter system;
* `AffineArrangement.isEilenbergMacLaneSpaceOne_pureSubgroup`: the space of the ordered
  configurations of `n` points of `ℂ` is a space of type `K(π, 1)` for the pure braid group `π`;
* `AffineArrangement.isMulTorsionFree_braidGroup`: the braid groups are torsion-free.

## References

* E. Artin, *Theory of braids*, Ann. of Math. 48 (1947), 101–126.
* R. Fox, L. Neuwirth, *The braid groups*, Math. Scand. 10 (1962), 119–126.
* E. Fadell, L. Neuwirth, *Configuration spaces*, Math. Scand. 10 (1962), 111–118.
* P. Deligne, *Les immeubles des groupes de tresses généralisés*, Invent. Math. 17 (1972), 273–302.
-/

@[expose] public section

open TauCeti CategoryTheory

namespace TopComb.AffineArrangement

open Gallery

/-- The region of the braid arrangement that contains a point with different coordinates. -/
noncomputable def braidRegion {W : Type*} [LinearOrder W] (x : W → ℝ) (hx : Function.Injective x) :
    Region (braidForms W) where
  face := faceOf _ x
  ne_zero i := sign_ne_zero.2 (sub_ne_zero.2 (hx.ne i.2.ne))

theorem signs_braidRegion {W : Type*} [LinearOrder W] {x : W → ℝ} (hx : Function.Injective x)
    (i : {p : W × W // p.1 < p.2}) :
    (braidRegion x hx).signs i = SignType.sign (x i.1.1 - x i.1.2) := rfl

theorem signs_braidRegion_eq_iff {W : Type*} [LinearOrder W] {x y : W → ℝ}
    (hx : Function.Injective x) (hy : Function.Injective y) (i : {p : W × W // p.1 < p.2}) :
    (braidRegion x hx).signs i = (braidRegion y hy).signs i ↔
      (x i.1.1 < x i.1.2 ↔ y i.1.1 < y i.1.2) := by
  rw [signs_braidRegion, signs_braidRegion]
  rcases lt_or_gt_of_ne (hx.ne i.2.ne) with h1 | h1 <;>
    rcases lt_or_gt_of_ne (hy.ne i.2.ne) with h2 | h2 <;>
    simp [h1, h2, h1.not_gt, h2.not_gt, sign_neg, sign_pos]

theorem exists_braidRegion_eq {W : Type*} [LinearOrder W] (C : Region (braidForms W)) :
    ∃ (x : W → ℝ) (hx : Function.Injective x), braidRegion x hx = C := by
  obtain ⟨⟨s, x, hs⟩, h⟩ := C
  subst hs
  have hx : Function.Injective x := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h2 | h2
    · exact sign_ne_zero.1 (h ⟨(a, b), h2⟩) (sub_eq_zero.2 hab)
    · exact sign_ne_zero.1 (h ⟨(b, a), h2⟩) (sub_eq_zero.2 hab.symm)
  exact ⟨x, hx, rfl⟩

variable {n : ℕ}

theorem injective_perm_inv (σ : Equiv.Perm (Fin n)) :
    Function.Injective fun a => ((σ⁻¹ a : Fin n) : ℝ) :=
  fun _ _ h => σ⁻¹.injective (Fin.ext (Nat.cast_injective h))

/-- The region of the points `x` with `x (σ 0) < x (σ 1) < ⋯`. -/
noncomputable def permRegion (σ : Chambers (permCoxeterSystem n)) : Region (braidForms (Fin n)) :=
  braidRegion _ (injective_perm_inv σ.elt)

theorem signs_permRegion_eq_iff (σ τ : Chambers (permCoxeterSystem n))
    (i : {p : Fin n × Fin n // p.1 < p.2}) :
    (permRegion σ).signs i = (permRegion τ).signs i ↔
      (σ.elt⁻¹ i.1.1 < σ.elt⁻¹ i.1.2 ↔ τ.elt⁻¹ i.1.1 < τ.elt⁻¹ i.1.2) :=
  (signs_braidRegion_eq_iff _ _ i).trans (by simp only [Nat.cast_lt, Fin.val_fin_lt])

/-- **The correspondence of permutations and regions is an isometry**: the number of the hyperplanes
that separate two regions is the length of the quotient of the permutations. -/
theorem d_permRegion (σ τ : Chambers (permCoxeterSystem n)) :
    d (permRegion σ) (permRegion τ) = d σ τ := by
  rw [Region.d_def]
  change _ = (permCoxeterSystem n).length (σ.elt⁻¹ * τ.elt)
  rw [permCoxeterSystem_length_eq_card_inversion, ← Set.ncard_coe_finset]
  symm
  have hord : ∀ p : Fin n × Fin n, p ∈ ((Finset.univ.filter fun p : Fin n × Fin n =>
      p.1 < p.2 ∧ (σ.elt⁻¹ * τ.elt) p.2 < (σ.elt⁻¹ * τ.elt) p.1 : Finset (Fin n × Fin n)) :
        Set (Fin n × Fin n)) ↔ p.1 < p.2 ∧ σ.elt⁻¹ (τ.elt p.2) < σ.elt⁻¹ (τ.elt p.1) := fun p =>
    Finset.mem_coe.trans (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
  have hinv : ∀ a, τ.elt⁻¹ (τ.elt a) = a := τ.elt.symm_apply_apply
  have hinv' : ∀ a, τ.elt (τ.elt⁻¹ a) = a := τ.elt.apply_symm_apply
  have hne : ∀ p : Fin n × Fin n, p.1 < p.2 → ¬ τ.elt p.1 < τ.elt p.2 → τ.elt p.2 < τ.elt p.1 :=
    fun p h h1 => lt_of_le_of_ne (not_lt.1 h1) (τ.elt.injective.ne h.ne')
  refine Set.ncard_congr
    (fun p hp => if h : τ.elt p.1 < τ.elt p.2 then ⟨(τ.elt p.1, τ.elt p.2), h⟩ else
      ⟨(τ.elt p.2, τ.elt p.1), hne p ((hord p).1 hp).1 h⟩) ?_ ?_ ?_
  · intro p hp
    obtain ⟨h1, h2⟩ := (hord p).1 hp
    change ¬ _
    rw [signs_permRegion_eq_iff]
    split_ifs with h
    · rw [hinv, hinv]
      exact fun h' => h2.not_gt (h'.2 h1)
    · rw [hinv, hinv]
      exact fun h' => h1.not_gt (h'.1 h2)
  · intro p q hp hq hpq
    obtain ⟨h1, -⟩ := (hord p).1 hp
    obtain ⟨h2, -⟩ := (hord q).1 hq
    split_ifs at hpq <;> simp only [Subtype.mk.injEq, Prod.mk.injEq,
      EmbeddingLike.apply_eq_iff_eq] at hpq
    · exact Prod.ext hpq.1 hpq.2
    · exact absurd h1 (hpq.1 ▸ hpq.2 ▸ h2.not_gt)
    · exact absurd h1 (hpq.1 ▸ hpq.2 ▸ h2.not_gt)
    · exact Prod.ext hpq.2 hpq.1
  · rintro ⟨⟨a, b⟩, hab⟩ h
    replace h : ¬ _ := h
    rw [signs_permRegion_eq_iff] at h
    rcases lt_or_gt_of_ne (τ.elt⁻¹.injective.ne hab.ne) with h1 | h1
    · refine ⟨(τ.elt⁻¹ a, τ.elt⁻¹ b), ?_, ?_⟩
      · have h2 : σ.elt⁻¹ b < σ.elt⁻¹ a := by
          refine lt_of_le_of_ne (not_lt.1 fun h2 => h (iff_of_true h2 h1)) ?_
          exact σ.elt⁻¹.injective.ne hab.ne'
        refine (hord _).2 ⟨h1, ?_⟩
        rwa [hinv', hinv']
      · simp [hab]
    · refine ⟨(τ.elt⁻¹ b, τ.elt⁻¹ a), ?_, ?_⟩
      · have h2 : σ.elt⁻¹ a < σ.elt⁻¹ b := by
          by_contra h2
          exact h (iff_of_false h2 h1.not_gt)
        refine (hord _).2 ⟨h1, ?_⟩
        rwa [hinv', hinv']
      · simp [hab.not_gt]

/-- **The regions of the braid arrangement are the permutations.** -/
noncomputable def permRegionEquiv (n : ℕ) :
    Chambers (permCoxeterSystem n) ≃ Region (braidForms (Fin n)) :=
  Equiv.ofBijective permRegion ⟨fun σ τ h => eq_of_d_eq_zero (by rw [← d_permRegion, h, d_self]),
    fun C => by
      obtain ⟨x, hx, rfl⟩ := exists_braidRegion_eq C
      have h1 : StrictMono (x ∘ Tuple.sort x) :=
        (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Equiv.injective _))
      refine ⟨⟨Tuple.sort x⟩, Region.ext fun i => ?_⟩
      refine (signs_braidRegion_eq_iff _ _ i).2 ?_
      have h2 := h1.lt_iff_lt (a := (Tuple.sort x)⁻¹ i.1.1) (b := (Tuple.sort x)⁻¹ i.1.2)
      simpa using h2.symm⟩

/-- The vertex groups of the groupoid of galleries of the braid arrangement in `ℝ ^ n` are
isomorphic to the pure braid group with `n` strands. -/
noncomputable def vertexGroupEquivPureSubgroup (n : ℕ) (σ : Chambers (permCoxeterSystem n)) :
    (gpt (permRegion σ) ⟶ gpt (permRegion σ)) ≃* BraidGroup.pureSubgroup n :=
  ((vertexGroupEquiv (permRegionEquiv n) d_permRegion σ).symm.trans
    (Chambers.pureArtinEquiv (permCoxeterSystem n) σ)).trans
    (MulEquiv.subgroupCongr (Subgroup.ext fun b => by
      rw [BraidGroup.mem_pureSubgroup, MonoidHom.mem_ker, BraidGroup.permHom_eq_toCoxeterGroup]))

/-- **The space of the ordered configurations of `n` points of the plane is a space of type
`K(π, 1)`, where `π` is the pure braid group** with `n` strands, the kernel of the homomorphism from
the group with Artin's presentation to the symmetric group. -/
theorem isEilenbergMacLaneSpaceOne_pureSubgroup (z : InverseBundle.OrderedConfiguration ℂ n) :
    IsEilenbergMacLaneSpaceOne (BraidGroup.pureSubgroup n)
      (InverseBundle.OrderedConfiguration ℂ n) z :=
  (isEilenbergMacLaneSpaceOne_injective (permRegion ⟨1⟩) z).of_mulEquiv
    (vertexGroupEquivPureSubgroup n ⟨1⟩)

/-- **The fundamental group of the space of the ordered configurations** of `n` points of the plane
is the pure braid group with `n` strands. -/
theorem nonempty_fundamentalGroup_mulEquiv_pureSubgroup
    (z : InverseBundle.OrderedConfiguration ℂ n) :
    Nonempty (FundamentalGroup (InverseBundle.OrderedConfiguration ℂ n) z ≃*
      BraidGroup.pureSubgroup n) :=
  (isEilenbergMacLaneSpaceOne_pureSubgroup z).nonempty_fundamentalGroupMulEquiv

/-- **The braid groups are torsion-free.** -/
instance isMulTorsionFree_braidGroup : IsMulTorsionFree (BraidGroup n) :=
  Chambers.isMulTorsionFree_artinGroup (permCoxeterSystem n)

end TopComb.AffineArrangement
