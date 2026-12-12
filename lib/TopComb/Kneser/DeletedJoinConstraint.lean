module

public import TopComb.Kneser.Sarkaria

/-!
# Color constraints on deleted joins

The deleted-join construction in Theorem 5.4 of arXiv:1710.09434 can be expressed with
continuous distance coordinates. Distances to the coordinate subspaces carried by the
color-avoidance complexes give an equivariant constraint in the reduced permutation
representation. Its zeros lie in the deleted join of the prescribed subcomplex.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

variable {n r c : ℕ} {K L : Cx n}

/-- The deleted `r`-fold join of a complex, in join coordinates. -/
def deletedJoin (r : ℕ) (K : Cx n) : Set (Fin r → Fin (n + 1) → ℝ) :=
  SigmaK K (fun _ => n)

theorem mem_deletedJoin {z : Fin r → Fin (n + 1) → ℝ} :
    z ∈ deletedJoin r K ↔ z ∈ J r n ∧
      ∀ i, (supp (z i)).Nonempty → supp (z i) ∈ K.faces := by
  constructor
  · exact fun hz => ⟨hz.1.1, hz.2⟩
  · rintro ⟨hz, hK⟩
    exact ⟨⟨hz, 1, fun i => (card_le_univ _).trans (by simp)⟩, hK⟩

/-- The coordinate subspaces carried by the faces of a complex, including the zero vector. -/
def Cx.coordinateUnion (K : Cx n) : Set (Fin (n + 1) → ℝ) :=
  {x | (supp x).Nonempty → supp x ∈ K.faces}

theorem Cx.zero_mem_coordinateUnion (K : Cx n) : 0 ∈ K.coordinateUnion := by
  simp [Cx.coordinateUnion, supp_zero]

/-- The coordinate subspaces of a finite complex form a closed set. This supplies the
distance coordinates in the continuous proof of Theorem 5.4 of arXiv:1710.09434. -/
theorem Cx.isClosed_coordinateUnion (K : Cx n) : IsClosed K.coordinateUnion := by
  classical
  refine isClosed_of_closure_subset fun x hx hne => ?_
  let U : Set (Fin (n + 1) → ℝ) := ⋂ v ∈ supp x, {y | y v ≠ 0}
  have hU : IsOpen U := isOpen_biInter_finset fun v _ =>
    isOpen_ne_fun (continuous_apply v) continuous_const
  have hxU : x ∈ U := Set.mem_iInter₂.2 fun v hv => mem_supp.1 hv
  obtain ⟨y, hyU, hy⟩ := mem_closure_iff.1 hx U hU hxU
  have hsub : supp x ⊆ supp y := fun v hv => mem_supp.2 (Set.mem_iInter₂.1 hyU v hv)
  exact K.down_closed _ (hy (hne.mono hsub)) _ hsub hne

/-- The deleted join is closed in its finite-dimensional coordinate space. -/
theorem isClosed_deletedJoin (r : ℕ) (K : Cx n) : IsClosed (deletedJoin r K) := by
  have heq : deletedJoin r K = J r n ∩ ⋂ i : Fin r,
      (fun z : Fin r → Fin (n + 1) → ℝ => z i) ⁻¹' K.coordinateUnion := by
    ext z
    simp only [mem_deletedJoin, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
    rfl
  rw [heq]
  exact (isClosed_J n).inter (isClosed_iInter fun i =>
    K.isClosed_coordinateUnion.preimage (continuous_apply i))

theorem deletedJoin_mono (hKL : K.faces ⊆ L.faces) :
    deletedJoin r K ⊆ deletedJoin r L := by
  intro z hz
  rw [mem_deletedJoin] at hz ⊢
  exact ⟨hz.1, fun i hi => hKL (hz.2 i hi)⟩

theorem tupAct_mem_deletedJoin (π : Equiv.Perm (Fin r))
    {z : Fin r → Fin (n + 1) → ℝ} (hz : z ∈ deletedJoin r K) :
    tupAct π z ∈ deletedJoin r K := tupAct_mem_SigmaK π hz

/-- A proper `c`-coloring gives a continuous equivariant map into `W_r^{⊕c}` whose
zero set in the ambient deleted join is the prescribed deleted join. This is the color
constraint in Theorem 5.4 of arXiv:1710.09434. -/
theorem exists_deletedJoinConstraint (hKL : K.faces ⊆ L.faces)
    (hc : KGColorable r c K L) :
    ∃ g : (Fin r → Fin (n + 1) → ℝ) → Fin r → Fin c → ℝ,
      Continuous g ∧ (∀ z, g z ∈ W r c) ∧
      (∀ π z, g (tupAct π z) = tupAct π (g z)) ∧
      ∀ z ∈ deletedJoin r L, g z = 0 ↔ z ∈ deletedJoin r K := by
  classical
  obtain ⟨A, hA, hAK⟩ := exists_unavoidable_of_kgColorable hKL hc
  let ρ : Fin c → (Fin (n + 1) → ℝ) → ℝ := fun j x =>
    Metric.infDist x (A j).coordinateUnion
  have hρc : ∀ j, Continuous (ρ j) := fun j => Metric.continuous_infDist_pt _
  have hρ0 : ∀ j x, ρ j x = 0 ↔ x ∈ (A j).coordinateUnion := fun j x =>
    ((A j).isClosed_coordinateUnion.mem_iff_infDist_zero
      ⟨0, (A j).zero_mem_coordinateUnion⟩).symm
  let g : (Fin r → Fin (n + 1) → ℝ) → Fin r → Fin c → ℝ :=
    fun z => pr (fun i j => ρ j (z i))
  refine ⟨g, continuous_pr.comp (continuous_pi fun i => continuous_pi fun j =>
    (hρc j).comp (continuous_apply i)), fun z => pr_mem_W _,
    fun π z => pr_tupAct π (fun i j => ρ j (z i)), fun z hz => ?_⟩
  rw [mem_deletedJoin] at hz ⊢
  constructor
  · intro hg
    have heq : ∀ i l, (fun j => ρ j (z i)) = fun j => ρ j (z l) :=
      pr_eq_zero_iff.1 hg
    refine ⟨hz.1, fun i hi => ?_⟩
    rw [← hAK]
    refine ⟨hz.2 i hi, fun j => ?_⟩
    have hex : ∃ l : Fin r, z l ∈ (A j).coordinateUnion := by
      by_cases hne : ∀ l, (supp (z l)).Nonempty
      · obtain ⟨l, hl⟩ := hA j (fun l => supp (z l))
          (fun l => hz.2 l (hne l)) hz.1.2.2
        exact ⟨l, fun _ => hl⟩
      · push Not at hne
        obtain ⟨l, hl⟩ := hne
        exact ⟨l, fun h => (h.ne_empty hl).elim⟩
    obtain ⟨l, hl⟩ := hex
    have hzero : ρ j (z i) = 0 :=
      (congrFun (heq i l) j).trans ((hρ0 j (z l)).2 hl)
    exact ((hρ0 j (z i)).1 hzero) hi
  · intro hK
    have hzero : ∀ i j, ρ j (z i) = 0 := by
      intro i j
      apply (hρ0 j (z i)).2
      intro hi
      have hmem := hK.2 i hi
      rw [← hAK] at hmem
      exact hmem.2 j
    change pr (fun i j => ρ j (z i)) = 0
    simp only [hzero]
    exact pr_eq_zero_iff.2 (fun _ _ => rfl)

end TopComb
