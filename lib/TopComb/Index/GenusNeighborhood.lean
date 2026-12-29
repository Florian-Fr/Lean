module

public import TopComb.Index.FreeActionJoin
public import TopComb.Dimension.FreeAction
public import TopComb.Basic.AverageGroup

@[expose] public section

/-!
# Extending a genus cover to a neighborhood

For a normal finite-group space, a closed invariant subset with genus at
most `m` has an invariant open neighborhood of genus at most `m`.
Extend the matrix coordinates of the genus-to-join map equivariantly;
the open slice for a column is the locus where its identity coordinate
is positive and strictly dominates the other coordinates.
-/

noncomputable section
open Set Finset
namespace TopComb.GroupGenus

/-- The sharp genus bound extends from a closed invariant subset to an
invariant open neighborhood. -/
theorem exists_open_genusLE_of_closed {G X : Type} [Group G] [Fintype G]
    [TopologicalSpace X] [NormalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {Z : SubMulAction G X} (hZ : IsClosed (Z : Set X)) {m : ℕ}
    (hgen : GenusLE G Z m) :
    ∃ U : SubMulAction G X, IsOpen (U : Set X) ∧ (Z : Set X) ⊆ U ∧ GenusLE G U m := by
  classical
  have : NormalSpace Z := hZ.isClosedEmbedding_subtypeVal.normalSpace
  have : ContinuousConstSMul G Z :=
    ⟨fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨p, hp, hpe⟩ := hgen.exists_map_groupDeletedJoin
  let act (g : G) : (G → Fin m → ℝ) →ₗ[ℝ] (G → Fin m → ℝ) :=
    { toFun := partShift g
      map_add' := fun a b => rfl
      map_smul' := fun a b => rfl }
  let p₀ : X → G → Fin m → ℝ := fun x => if hx : x ∈ Z then p ⟨x, hx⟩ else 0
  have hp₀ (x : Z) : p₀ x.1 = p x := by simp [p₀]
  have hp₀c : ContinuousOn p₀ (Z : Set X) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact p.continuous.congr (fun x => (hp₀ x).symm)
  have hp₀e (g : G) (x : X) (hx : x ∈ Z) : p₀ (g • x) = act g (p₀ x) := by
    rw [show p₀ (g • x) = p (g • (⟨x, hx⟩ : Z)) from hp₀ (g • (⟨x, hx⟩ : Z)), hp₀ ⟨x, hx⟩, hpe]
    rfl
  obtain ⟨F, hFc, -, hFe, hFZ⟩ := exists_equivariant_extension_group
    (actX := fun (g : G) x => g • x) (actV := act)
    ⟨one_smul G, mul_smul⟩ (fun g => continuous_const_smul g)
    ⟨partShift_one, partShift_mul⟩ hZ (fun g x hx => Z.smul_mem g hx)
    (S := ⊤) (fun _ _ _ => Submodule.mem_top) hp₀c (fun _ _ => Submodule.mem_top) hp₀e
  have he (g : G) (x : X) (h : G) (i : Fin m) : F (g • x) h i = F x (g⁻¹ * h) i := by
    rw [hFe]
    rfl
  let V : Fin m → Set X := fun i =>
    {x | 0 < F x 1 i ∧ ∀ g : G, g ≠ 1 → F x g i < F x 1 i}
  have hVo (i : Fin m) : IsOpen (V i) := by
    have hVeq : V i = {x | 0 < F x 1 i} ∩
        ⋂ g : G, ⋂ (_ : g ≠ 1), {x | F x g i < F x 1 i} := by
      ext x; simp [V]
    rw [hVeq]
    exact (isOpen_lt continuous_const ((continuous_apply_apply 1 i).comp hFc)).inter
      (isOpen_iInter_of_finite fun g => isOpen_iInter_of_finite fun _ =>
        isOpen_lt ((continuous_apply_apply g i).comp hFc) ((continuous_apply_apply 1 i).comp hFc))
  have hVs (i : Fin m) : IsOpenSlice G (V i) := by
    refine ⟨hVo i, fun g x hx hgx => ?_⟩
    by_contra hg
    have h1 := hx.2 g⁻¹ (inv_ne_one.mpr hg)
    have h2 := hgx.2 g hg
    rw [he, he, inv_mul_cancel, mul_one] at h2
    linarith
  let U : SubMulAction G X :=
    ⟨⋃ i, sat G (V i), fun g x hx => by
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i, smul_mem_sat g hi⟩⟩
  have hUo : IsOpen (U : Set X) := isOpen_iUnion fun i => isOpen_sat (hVo i)
  have hZU : (Z : Set X) ⊆ U := by
    intro x hx
    let z : Z := ⟨x, hx⟩
    have hF : F x = p z := (hFZ x hx).trans (hp₀ z)
    have hsum : ∑ g : G, ∑ i : Fin m, F x g i = 1 := by rw [hF]; exact (hp z).2.1
    obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum]; exact one_ne_zero)
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
    have hpos : 0 < F x g i := lt_of_le_of_ne (hF ▸ (hp z).1 g i) hi.symm
    refine mem_iUnion.mpr ⟨i, mem_sat.mpr ⟨g⁻¹, ?_⟩⟩
    change 0 < F (g⁻¹ • x) 1 i ∧ ∀ h : G, h ≠ 1 → F (g⁻¹ • x) h i < F (g⁻¹ • x) 1 i
    simp only [he, inv_inv, mul_one]
    refine ⟨hpos, fun h hh => ?_⟩
    have hne : g * h ≠ g := fun heq => hh (mul_eq_left.mp heq)
    have hz0 : F x (g * h) i = 0 := by
      by_contra hn
      rw [hF] at hn hi
      exact Finset.disjoint_left.mp ((hp z).2.2 (g * h) g hne) (mem_supp.mpr hn) (mem_supp.mpr hi)
    rw [hz0]
    exact hpos
  refine ⟨U, hUo, hZU, ?_⟩
  refine ⟨fun i => Subtype.val ⁻¹' V i,
    fun i => ⟨(hVo i).preimage continuous_subtype_val, fun g x hx hgx => (hVs i).2 g x.1 hx hgx⟩, fun x => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp x.2
  obtain ⟨g, hg⟩ := mem_sat.mp hi
  exact ⟨i, g, hg⟩

end TopComb.GroupGenus
