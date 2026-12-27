module

public import TopComb.Arrangement.Levels.CellVertices
public import TopComb.Cuttings.GenericCuttings

@[expose] public section

/-!
# Simplices in general position with a family of hyperplanes

A finite family of affine forms in general position can be extended by further forms, such that the
whole family is in general position. So for finitely many given points there is a simplex with the
points in its interior, such that the walls of the simplex are in general position with the
hyperplanes of the family.

## Main results

* `TopComb.KSets.exists_isGeneralPosition_sumElim`: extension by finitely many forms.
* `TopComb.KSets.exists_walls_of_isGeneralPosition`: a bounded polyhedron with `d + 1` walls in
  general position with the family, with given points in its interior.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  pp. 160–161 and 268.
-/

open Module TopComb.AffineArrangement TopComb.Cuttings

namespace TopComb.KSets

section Extension

variable {K V ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] [FiniteDimensional K V] {f : ι → V →ᵃ[K] K}

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Linear independence of a family on `Option ι`. -/
private theorem linearIndepOn_option {M : Type*} [AddCommGroup M] [Module K M] {G : Option ι → M}
    {s : Finset (Option ι)}
    (h1 : LinearIndepOn K (fun i => G (some i)) (s.eraseNone : Set ι))
    (h2 : none ∈ s → G none ∉ Submodule.span K ((fun i => G (some i)) '' (s.eraseNone : Set ι))) :
    LinearIndepOn K G (s : Set (Option ι)) := by
  have h3 := LinearIndepOn.image_of_comp some G h1
  by_cases h : none ∈ s
  · have h4 : (s : Set (Option ι)) = insert none (some '' (s.eraseNone : Set ι)) := by
      ext (_ | o) <;> simp [h]
    rw [h4]
    refine h3.insert ?_
    rw [Set.image_image]
    exact h2 h
  · have h4 : (s : Set (Option ι)) = some '' (s.eraseNone : Set ι) := by
      ext (_ | o) <;> simp [h]
    rw [h4]
    exact h3

/-- A finite family of affine forms in general position can be extended by one form. -/
theorem exists_isGeneralPosition_option [Finite ι] (hf : IsGeneralPosition f) :
    ∃ g : V →ᵃ[K] K, IsGeneralPosition fun o : Option ι => o.elim g f := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨l, hl⟩ := exists_isGenericHeight f
  have h1 : ∀ t : {t : Finset ι // t.card = finrank K V}, ∃ x, ∀ i ∈ t.1, f i x = 0 := fun t => by
    obtain ⟨x, hx⟩ := ((hf t.1).1 t.2.le).1
    exact ⟨x, (mem_flat.1 hx).2⟩
  choose x hx using h1
  obtain ⟨c, hc⟩ := Set.Finite.exists_notMem (Set.finite_range fun t => -l (x t))
  let g : V →ᵃ[K] K := l.toAffineMap + AffineMap.const K V c
  have hg : ∀ y, g y = l y + c := fun y => rfl
  have hgl : g.linear = l := by
    ext y
    have := linear_sub g y 0
    rw [sub_zero, hg, hg, map_zero] at this
    rw [this]
    ring
  have hc1 : ∀ s : Finset (Option ι), none ∈ s → s.eraseNone.card + 1 = s.card := fun s h => by
    have := Finset.card_pos.2 ⟨_, h⟩
    rw [Finset.card_eraseNone_of_mem h]
    omega
  have hc2 : ∀ s : Finset (Option ι), none ∉ s → s.eraseNone.card = s.card := fun s h =>
    Finset.card_eraseNone_of_notMem h
  refine ⟨g, isGeneralPosition_iff_linearIndepOn.2 ⟨fun s hs => ?_, fun s hs => ?_⟩⟩
  · refine linearIndepOn_option (G := fun o : Option ι => (o.elim g f).linear)
      (hf.linearIndepOn ((Finset.card_eraseNone_le s).trans hs)) fun h h2 => ?_
    obtain ⟨v, hv, hlv⟩ := hl s.eraseNone (by have := hc1 s h; omega)
    -- all forms in the span vanish at `v`
    have h3 : Submodule.span K ((fun i => (f i).linear) '' (s.eraseNone : Set ι)) ≤
        LinearMap.ker (LinearMap.applyₗ (R := K) (M₂ := K) v) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      exact hv i hi
    have h4 : g.linear v = 0 := h3 h2
    rw [hgl] at h4
    exact hlv h4
  · by_cases h : none ∈ s
    · have ht : s.eraseNone.card = finrank K V := by have := hc1 s h; omega
      refine linearIndepOn_option (G := fun o : Option ι => o.elim g f) ?_ fun _ h2 => ?_
      · let L : (V →ᵃ[K] K) →ₗ[K] V →ₗ[K] K :=
          { toFun := AffineMap.linear, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        refine LinearIndepOn.of_comp L ?_
        exact hf.linearIndepOn ht.le
      · -- all forms in the span vanish at the vertex
        have h3 : ∀ e ∈ Submodule.span K (f '' (s.eraseNone : Set ι)), e (x ⟨_, ht⟩) = 0 := by
          intro e he
          induction he using Submodule.span_induction with
          | mem e he =>
            obtain ⟨i, hi, rfl⟩ := he
            exact hx ⟨_, ht⟩ i hi
          | zero => rfl
          | add a b _ _ ha hb => rw [add_apply, ha, hb, add_zero]
          | smul a b _ hb => rw [smul_apply, hb, smul_zero]
        have h4 := h3 g h2
        rw [hg] at h4
        exact hc ⟨⟨_, ht⟩, by linear_combination -h4⟩
    · refine linearIndepOn_option (G := fun o : Option ι => o.elim g f) ?_ fun h' => absurd h' h
      exact (isGeneralPosition_iff_linearIndepOn.1 hf).2 _ ((hc2 s h).trans hs)

/-- **Extension of families in general position**: a finite family of affine forms in general
position can be extended by any finite number of forms. -/
theorem exists_isGeneralPosition_sumElim [Finite ι] (hf : IsGeneralPosition f) (κ : Type*)
    [Finite κ] : ∃ g : κ → V →ᵃ[K] K, IsGeneralPosition (Sum.elim f g) := by
  induction κ using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨g ∘ e.symm, ?_⟩
    convert hg.comp_injective (Equiv.sumCongr (Equiv.refl ι) e.symm).injective using 1
    funext x
    rcases x with x | x <;> rfl
  | h_empty =>
    refine ⟨PEmpty.elim, ?_⟩
    convert hf.comp_injective (Equiv.sumEmpty ι PEmpty).injective using 1
    funext x
    rcases x with x | x
    · rfl
    · exact x.elim
  | h_option ih =>
    rename_i α _
    obtain ⟨g, hg⟩ := ih
    obtain ⟨g', h⟩ := exists_isGeneralPosition_option hg
    refine ⟨fun o => o.elim g' g, ?_⟩
    let e : ι ⊕ Option α → Option (ι ⊕ α) :=
      Sum.elim (fun i => some (.inl i)) fun o => o.elim none fun j => some (.inr j)
    have he : Function.Injective e := by
      rintro (i | _ | i) (j | _ | j) h <;> simp_all [e]
    convert h.comp_injective he using 1
    funext y
    rcases y with y | _ | y <;> rfl

end Extension

section Walls

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : ι → E →ᵃ[ℝ] ℝ}

/-- Suitable multiples of `d + 1` affine forms in general position add up to `1`. -/
theorem exists_sum_mul_eq_one {w : Fin (finrank ℝ E + 1) → E →ᵃ[ℝ] ℝ} (hw : IsGeneralPosition w) :
    ∃ c : Fin (finrank ℝ E + 1) → ℝ, (∀ j, c j ≠ 0) ∧ ∀ x, ∑ j, c j * w j x = 1 := by
  classical
  have h1 : LinearIndependent ℝ w := by
    have h2 := (isGeneralPosition_iff_linearIndepOn.1 hw).2 Finset.univ (by simp)
    rwa [Finset.coe_univ, linearIndepOn_univ_iff] at h2
  have happ : ∀ (c : Fin (finrank ℝ E + 1) → ℝ) x, (∑ j, c j • (w j).linear) x =
      ∑ j, c j * w j x - ∑ j, c j * w j 0 := fun c x => by
    rw [LinearMap.sum_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, smul_eq_mul, ← mul_sub, ← linear_sub, sub_zero]
  have h2 : ¬LinearIndependent ℝ fun j => (w j).linear := fun h3 => by
    have h4 := h3.fintype_card_le_finrank
    rw [show finrank ℝ (E →ₗ[ℝ] ℝ) = finrank ℝ E from Subspace.dual_finrank_eq,
      Fintype.card_fin] at h4
    omega
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 h2
  have h3 : ∀ x, ∑ j, c j * w j x = ∑ j, c j * w j 0 := fun x => by
    rw [← sub_eq_zero, ← happ, hc, LinearMap.zero_apply]
  have h4 : ∑ j, c j * w j 0 ≠ 0 := fun h0 => by
    refine hi (Fintype.linearIndependent_iff.1 h1 c ?_ i)
    ext x
    rw [sum_smul_apply, h3, h0]
    rfl
  refine ⟨fun j => (∑ j, c j * w j 0)⁻¹ * c j, fun j => mul_ne_zero (inv_ne_zero h4) fun hj =>
    hi ?_, fun x => ?_⟩
  · -- the other linear parts are linearly independent
    have h5 := hw.linearIndepOn (t := Finset.univ.erase j) (by simp)
    have h6 : ∑ i ∈ Finset.univ.erase j, c i • (w i).linear = 0 := by
      rw [← hc, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hj, zero_smul, zero_add]
    by_cases hij : i = j
    · rw [hij, hj]
    · exact linearIndepOn_finset_iff.1 h5 c h6 i (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩)
  · simp only [mul_assoc]
    rw [← Finset.mul_sum, h3 x, inv_mul_cancel₀ h4]

omit [FiniteDimensional ℝ E] in
private theorem isGeneralPosition_of_sumElim {κ : Type*} {w : κ → E →ᵃ[ℝ] ℝ}
    (h : IsGeneralPosition (Sum.elim f w)) : IsGeneralPosition w := by
  have h1 := h.comp_injective (e := Sum.inr) Sum.inr_injective
  rwa [Sum.elim_comp_inr] at h1

/-- A finite family in general position can be extended by `d + 1` forms that add up to `1`. -/
private theorem exists_walls_sum_eq_one [Finite ι] (hf : IsGeneralPosition f) :
    ∃ w : Fin (finrank ℝ E + 1) → E →ᵃ[ℝ] ℝ, IsGeneralPosition (Sum.elim f w) ∧
      ∀ x, ∑ j, w j x = 1 := by
  obtain ⟨g, hg⟩ := exists_isGeneralPosition_sumElim hf (Fin (finrank ℝ E + 1))
  obtain ⟨c, hc, h1⟩ := exists_sum_mul_eq_one (isGeneralPosition_of_sumElim hg)
  refine ⟨fun j => c j • g j, ?_, h1⟩
  have h2 := (isGeneralPosition_smul_iff (f := Sum.elim f g) (c := Sum.elim (fun _ => 1) c)
    (by rintro (i | j); exacts [one_ne_zero, hc j])).2 hg
  have h3 : Sum.elim f (fun j => c j • g j) =
      fun k => Sum.elim (fun _ => (1 : ℝ)) c k • Sum.elim f g k := by
    funext k
    rcases k with i | j
    · exact (one_smul ℝ (f i)).symm
    · rfl
  rw [h3]
  exact h2

/-- **A large simplex in general position with a family of hyperplanes**: for a finite family of
affine forms in general position and finitely many points there are `d + 1` further forms, the
walls, such that the whole family is in general position, the points at which all walls are
nonnegative form a bounded set, and the walls are positive at the given points. -/
theorem exists_walls_of_isGeneralPosition [Finite ι] (hf : IsGeneralPosition f) {Y : Set E}
    (hY : Y.Finite) : ∃ W : Fin (finrank ℝ E + 1) → E →ᵃ[ℝ] ℝ, IsGeneralPosition (Sum.elim f W) ∧
      Bornology.IsBounded {x | ∀ j, 0 ≤ W j x} ∧ ∀ y ∈ Y, ∀ j, 0 < W j y := by
  obtain ⟨w, hw, h1⟩ := exists_walls_sum_eq_one hf
  have hw' : IsGeneralPosition w := isGeneralPosition_of_sumElim hw
  let one : E →ᵃ[ℝ] ℝ := AffineMap.const ℝ E (1 : ℝ)
  -- the walls are moved away from the points
  have h2 := finite_setOf_not_isGeneralPosition hw (Sum.elim (fun _ => 0) fun _ => one)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ y ∈ Y, ∀ j, -w j y < M := by
    obtain ⟨M, hM⟩ := ((hY.prod (Set.finite_univ (α := Fin (finrank ℝ E + 1)))).image
      fun q => -w q.2 q.1).bddAbove
    exact ⟨M + 1, fun y hy j => (hM ⟨(y, j), ⟨hy, Set.mem_univ j⟩, rfl⟩).trans_lt (lt_add_one M)⟩
  obtain ⟨s, hsM, hs⟩ := (Set.Ioi_infinite M).exists_notMem_finite h2
  rw [Set.mem_ofPred_eq, not_not] at hs
  have hval : ∀ j x, (s • one + w j) x = s + w j x := fun j x => by
    rw [add_apply, smul_apply, AffineMap.const_apply, smul_eq_mul, mul_one]
  refine ⟨fun j => s • one + w j, ?_, ?_, fun y hy j => ?_⟩
  · have h3 : Sum.elim f (fun j => s • one + w j) = fun k =>
        s • Sum.elim (fun _ => 0) (fun _ => one) k + Sum.elim f w k := by
      funext k
      rcases k with i | j
      · change f i = s • (0 : E →ᵃ[ℝ] ℝ) + f i
        rw [smul_zero, zero_add]
      · rfl
    rw [h3]
    exact hs
  · simp only [hval]
    exact isBounded_walls hw' h1 s
  · rw [hval]
    linarith [hM y hy j, Set.mem_Ioi.1 hsM]

end Walls

end TopComb.KSets
