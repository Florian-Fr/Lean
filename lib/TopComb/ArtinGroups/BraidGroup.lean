module

public import TopComb.Arrangement.Deligne.PureBraidGroup
public import TopComb.ArtinGroups.OrbitSpace
public import TopComb.Smith.Singular

/-!
# The braid group is the fundamental group of the unordered configuration space of the plane

The symmetric group `S_n` acts on `ℝ ^ n` by permutations of the coordinates, and the braid
arrangement is its reflection arrangement. The complement of the complexified arrangement is the
space of the ordered configurations of `n` points of the plane, and its orbit space is the space of
the unordered configurations. So the theorem of E. Brieskorn and P. Deligne gives the theorem of
E. Artin, R. Fox and L. Neuwirth: the space of the unordered configurations is a `K(π, 1)`, and `π`
is the braid group with Artin's presentation

`⟨σ₁, …, σₙ₋₁ | σᵢ σⱼ = σⱼ σᵢ for |i - j| ≥ 2, σᵢ σⱼ σᵢ = σⱼ σᵢ σⱼ for |i - j| = 1⟩`.

## Main definitions

* `braidArrangement n`: the symmetric group with the braid arrangement.

## Main results

* `isEilenbergMacLaneSpaceOne_unorderedConfiguration`: **the space of the unordered configurations
  of `n` points of the plane is a `K(π, 1)` for the braid group**;
* `nonempty_fundamentalGroup_unorderedConfiguration`: the fundamental group.

## References

* E. Artin, *Theory of braids*, Ann. of Math. 48 (1947), 101–126.
* R. Fox, L. Neuwirth, *The braid groups*, Math. Scand. 10 (1962), 119–126.
-/

@[expose] public section

open TauCeti MulAction TopComb.InverseBundle

namespace TopComb.ArtinGroups

open Gallery AffineArrangement

/-- **The symmetric group with the braid arrangement**: a permutation acts on `ℝ ^ n` by the
permutation of the coordinates, and the region that corresponds to `1` is the one of the points with
increasing coordinates. -/
noncomputable def braidArrangement (n : ℕ) :
    CoxeterArrangement (permCoxeterSystem n) (braidForms (Fin n)) where
  act :=
    { toFun := fun σ => LinearEquiv.funCongrLeft ℝ ℝ σ.symm
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  base a := (a : ℝ)
  base_ne i := sub_ne_zero.2 fun h => i.2.ne (Fin.ext (Nat.cast_injective h))
  exists_form σ i := by
    rcases lt_or_gt_of_ne (σ.symm.injective.ne i.2.ne) with h | h
    · exact ⟨⟨(σ.symm i.1.1, σ.symm i.1.2), h⟩, 1, one_ne_zero, fun v => (one_mul _).symm⟩
    · refine ⟨⟨(σ.symm i.1.2, σ.symm i.1.1), h⟩, -1, neg_ne_zero.2 one_ne_zero, fun v => ?_⟩
      change v (σ.symm i.1.1) - v (σ.symm i.1.2) = -1 * (v (σ.symm i.1.2) - v (σ.symm i.1.1))
      ring
  ncard_ne σ τ := d_permRegion ⟨σ⟩ ⟨τ⟩
  exists_act_base y hy := by
    have hy' : Function.Injective y := fun a b hab => by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hy ⟨(a, b), h⟩ (sub_eq_zero.2 hab)
      · exact hy ⟨(b, a), h⟩ (sub_eq_zero.2 hab.symm)
    obtain ⟨w, hw⟩ := (permRegionEquiv n).surjective (braidRegion y hy')
    exact ⟨w.elt, fun i => congrArg (fun C => C.signs i) hw⟩
  simple_act s i hi a ha := by
    rw [permCoxeterSystem_simple] at hi ⊢
    have h1 : BraidGroup.transposition s i.1.2 < BraidGroup.transposition s i.1.1 := by
      by_contra h2
      have h3 := lt_of_le_of_ne (not_lt.1 h2) ((BraidGroup.transposition s).injective.ne i.2.ne)
      refine hi ((sign_neg (sub_neg.2 ?_)).trans (sign_neg (sub_neg.2 ?_)).symm)
      · exact Nat.cast_lt.2 i.2
      · have h4 : (BraidGroup.transposition s).symm = BraidGroup.transposition s := by
          rw [BraidGroup.transposition_eq_swap, Equiv.symm_swap]
        rw [← h4] at h3
        exact Nat.cast_lt.2 h3
    obtain ⟨h2, h3⟩ := BraidGroup.eq_strand_of_transposition_lt i.2 h1
    have h4 : a (BraidGroup.strand s) = a (BraidGroup.strandSucc s) := by
      rw [← h2, ← h3]
      exact sub_eq_zero.1 ha
    funext b
    change a ((BraidGroup.transposition s).symm b) = a b
    rw [BraidGroup.transposition_eq_swap, Equiv.symm_swap, Equiv.swap_apply_def]
    split_ifs with h5 h6
    · rw [h5, h4]
    · rw [h6, h4]
    · rfl

variable {n : ℕ}

/-- The complement of the complexified braid arrangement is the space of the ordered configurations
of `n` points of the plane. -/
noncomputable def configurationHomeomorph (n : ℕ) :
    (braidArrangement n).Complement ≃ₜ OrderedConfiguration ℂ n where
  toFun z := ⟨fun a => ⟨z.1.1 a, z.1.2 a⟩, fun a b hab => by
    by_contra hne
    have key : ∀ a b : Fin n, a < b → (⟨z.1.1 a, z.1.2 a⟩ : ℂ) ≠ ⟨z.1.1 b, z.1.2 b⟩ :=
      fun a b h h1 => (z.2 ⟨(a, b), h⟩).elim (· (sub_eq_zero.2 (congrArg Complex.re h1)))
        (· (sub_eq_zero.2 (congrArg Complex.im h1)))
    rcases lt_or_gt_of_ne hne with h | h
    · exact key a b h hab
    · exact key b a h hab.symm⟩
  invFun x := ⟨(fun a => (x.point a).re, fun a => (x.point a).im), fun i => by
    by_contra! h
    exact i.2.ne (x.point_injective (Complex.ext (sub_eq_zero.1 h.1) (sub_eq_zero.1 h.2)))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
    have h1 : Continuous fun z : (braidArrangement n).Complement => (z.1.1 a, z.1.2 a) :=
      (((continuous_apply a).comp (continuous_fst.comp continuous_subtype_val))).prodMk
        ((continuous_apply a).comp (continuous_snd.comp continuous_subtype_val))
    exact Complex.equivRealProdCLM.symm.continuous.comp h1
  continuous_invFun := by
    refine Continuous.subtype_mk (.prodMk (continuous_pi fun a => ?_)
      (continuous_pi fun a => ?_)) _
    · exact Complex.continuous_re.comp (OrderedConfiguration.continuous_point a)
    · exact Complex.continuous_im.comp (OrderedConfiguration.continuous_point a)

theorem configurationHomeomorph_smul (σ : Equiv.Perm (Fin n))
    (z : (braidArrangement n).Complement) :
    configurationHomeomorph n (σ • z) = σ • configurationHomeomorph n z := rfl

/-- **The space of the unordered configurations of `n` points of the plane is a `K(π, 1)`, and `π`
is the braid group** with Artin's presentation (E. Artin, R. Fox and L. Neuwirth). -/
theorem isEilenbergMacLaneSpaceOne_unorderedConfiguration
    (z : orbitRel.Quotient (Equiv.Perm (Fin n)) (OrderedConfiguration ℂ n)) :
    IsEilenbergMacLaneSpaceOne (BraidGroup n)
      (orbitRel.Quotient (Equiv.Perm (Fin n)) (OrderedConfiguration ℂ n)) z := by
  let e : (braidArrangement n).OrbitSpace ≃ₜ
      orbitRel.Quotient (Equiv.Perm (Fin n)) (OrderedConfiguration ℂ n) :=
    Smith.orbitRelQuotientHomeomorph (configurationHomeomorph n) configurationHomeomorph_smul
  exact ((braidArrangement n).isEilenbergMacLaneSpaceOne_orbitSpace
    isSimplicial_pairForm_braidPairs (e.symm z)).of_homotopyEquiv e.toHomotopyEquiv z

/-- **The fundamental group of the space of the unordered configurations** of `n` points of the
plane is the braid group with `n` strands. -/
theorem nonempty_fundamentalGroup_unorderedConfiguration
    (z : orbitRel.Quotient (Equiv.Perm (Fin n)) (OrderedConfiguration ℂ n)) :
    Nonempty (FundamentalGroup
      (orbitRel.Quotient (Equiv.Perm (Fin n)) (OrderedConfiguration ℂ n)) z ≃* BraidGroup n) :=
  (isEilenbergMacLaneSpaceOne_unorderedConfiguration z).nonempty_fundamentalGroupMulEquiv

end TopComb.ArtinGroups
