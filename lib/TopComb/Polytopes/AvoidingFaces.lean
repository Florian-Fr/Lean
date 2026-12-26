module

public import TopComb.Polytopes.DeletionBall
public import TopComb.Polytopes.Eulerian
public import TopComb.Nerve.UpperFiber
public import TopComb.Nerve.OrderComplex

/-!
# The faces that are not contained in a given face

Let `T` be a face of a polytope `P` other than `∅` and `P`. The poset of the proper faces of `P` that
are not contained in `T` is contractible (`TopComb.Polytopes.contractibleSpace_not_le`): in the
boundary sphere one removes the ball of the faces of `T`. More generally the same holds for the faces
that contain a given face `A ⊂ T` (`TopComb.Polytopes.contractibleSpace_ge_not_le`).

The proof is by induction on the dimension: the proper nonempty faces other than `T` form a ball,
and Quillen's fiber lemma removes the proper faces of `T`.
-/

@[expose] public section

open Set Convex TauCeti.AbstractSimplicialComplex

namespace TopComb.Polytopes

/-- An order isomorphism transports contractibility. -/
theorem contractibleSpace_of_orderIso {X Y : Type*} [PartialOrder X] [PartialOrder Y] (e : X ≃o Y)
    (h : ContractibleSpace (orderComplex X).Realization) :
    ContractibleSpace (orderComplex Y).Realization := by
  classical
  exact (Nerve.orderComplexHomeomorphOfOrderIso e).symm.contractibleSpace

/-- The upper fiber of the poset of the faces that are not contained in `T`, in an interval. -/
private theorem contractibleSpace_ge_of_forall {X Y : Type*} [PartialOrder X] [BoundedOrder X]
    [PartialOrder Y] [BoundedOrder Y] {A : X} (e : Set.Icc A ⊤ ≃o Y) {T : X} (hAT : A ≤ T)
    (h : ContractibleSpace (orderComplex {y : Y // ¬y ≤ e ⟨T, hAT, le_top⟩ ∧ y ≠ ⊤}).Realization) :
    ContractibleSpace (orderComplex {x : X // A ≤ x ∧ ¬x ≤ T ∧ x ≠ ⊤}).Realization := by
  have htop : e ⟨⊤, le_top, le_rfl⟩ = ⊤ := by
    rw [eq_top_iff, ← e.symm_apply_le]
    exact (e.symm ⊤).2.2
  have h1 : ∀ x : {x : X // A ≤ x ∧ ¬x ≤ T ∧ x ≠ ⊤},
      ¬e ⟨x.1, x.2.1, le_top⟩ ≤ e ⟨T, hAT, le_top⟩ ∧ e ⟨x.1, x.2.1, le_top⟩ ≠ ⊤ := by
    intro x
    rw [e.le_iff_le, ← htop, e.injective.ne_iff]
    exact ⟨x.2.2.1, fun h => x.2.2.2 (congrArg Subtype.val h)⟩
  have h2 : ∀ y : {y : Y // ¬y ≤ e ⟨T, hAT, le_top⟩ ∧ y ≠ ⊤},
      A ≤ (e.symm y.1).1 ∧ ¬(e.symm y.1).1 ≤ T ∧ (e.symm y.1).1 ≠ ⊤ := by
    intro y
    refine ⟨(e.symm y.1).2.1, fun h => y.2.1 ?_, fun h => y.2.2 ?_⟩
    · rw [← e.symm_apply_le]
      exact h
    · have h3 : e.symm y.1 = ⟨⊤, le_top, le_rfl⟩ := Subtype.ext h
      rw [← e.apply_symm_apply y.1, h3, htop]
  refine contractibleSpace_of_orderIso (OrderIso.symm
    { toFun := fun x => ⟨e ⟨x.1, x.2.1, le_top⟩, h1 x⟩
      invFun := fun y => ⟨(e.symm y.1).1, h2 y⟩
      left_inv := fun x => Subtype.ext (show (e.symm (e _)).1 = x.1 by rw [e.symm_apply_apply])
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      map_rel_iff' := fun {a b} =>
        e.le_iff_le (x := ⟨a.1, a.2.1, le_top⟩) (y := ⟨b.1, b.2.1, le_top⟩) }) h

section Step

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}

/-- The statement that the proper faces not contained in `T` are contractible, for all `T`. -/
private def Avoid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (P : Set E) : Prop :=
  ∀ T : FaceLattice P, T ≠ ⊥ → T ≠ ⊤ →
    ContractibleSpace (orderComplex {F : FaceLattice P // ¬F ≤ T ∧ F ≠ ⊤}).Realization

private theorem ge_of_avoid (hP : IsPolytope P)
    (ih : ∀ (n : ℕ) (Q : Set (EuclideanSpace ℝ (Fin n))), IsPolytope Q → faceRank Q < faceRank P →
      Avoid Q) {A T : FaceLattice P} (hA : A ≠ ⊥) (hAT : A < T) (hT : T ≠ ⊤) :
    ContractibleSpace (orderComplex {F : FaceLattice P // A ≤ F ∧ ¬F ≤ T ∧ F ≠ ⊤}).Realization := by
  obtain ⟨n, Q, hQ, hr, ⟨e⟩⟩ := exists_interval hP (le_top (a := A))
  have hApos : 0 < faceRank A.1 := by
    have := faceRank_lt hP (bot_lt_iff_ne_bot.2 hA)
    omega
  have hbot : e ⟨A, le_rfl, le_top⟩ = ⊥ := by
    rw [eq_bot_iff, ← e.le_symm_apply]
    exact (e.symm ⊥).2.1
  have htop : e ⟨⊤, le_top, le_rfl⟩ = ⊤ := by
    rw [eq_top_iff, ← e.symm_apply_le]
    exact (e.symm ⊤).2.2
  refine contractibleSpace_ge_of_forall e hAT.le (ih n Q hQ (by
    rw [FaceLattice.coe_top] at hr
    omega) _ ?_ ?_)
  · rw [← hbot, e.injective.ne_iff]
    exact fun h => hAT.ne' (congrArg Subtype.val h)
  · rw [← htop, e.injective.ne_iff]
    exact fun h => hT (congrArg Subtype.val h)

private theorem avoid_step (hP : IsPolytope P)
    (ih : ∀ (n : ℕ) (Q : Set (EuclideanSpace ℝ (Fin n))), IsPolytope Q → faceRank Q < faceRank P →
      Avoid Q) : Avoid P := by
  classical
  intro T hT0 hT1
  have h1 := faceRank_lt hP (bot_lt_iff_ne_bot.2 hT0)
  have h2 := faceRank_lt hP (lt_top_iff_ne_top.2 hT1)
  have hne : P.Nonempty := (FaceLattice.ne_bot_iff.1 hT0).mono T.2.subset
  rw [FaceLattice.coe_top, faceRank_of_nonempty hne] at h2
  rcases Nat.lt_or_ge (affineDim P) 2 with hd | hd
  · obtain ⟨A, B, hAB, hIoo⟩ := exists_pair_of_affineDim_eq_one hP (by omega)
    have hTmem : T ∈ ({A, B} : Set (FaceLattice P)) :=
      hIoo ▸ ⟨bot_lt_iff_ne_bot.2 hT0, lt_top_iff_ne_top.2 hT1⟩
    have hdim : ∀ F ∈ ({A, B} : Set (FaceLattice P)), faceRank F.1 = 1 := by
      intro F hF
      rw [← hIoo] at hF
      have h3 := faceRank_lt hP hF.1
      have h4 := faceRank_lt hP hF.2
      rw [FaceLattice.coe_top, faceRank_of_nonempty hne] at h4
      omega
    obtain ⟨C, hC, hCT⟩ : ∃ C ∈ ({A, B} : Set (FaceLattice P)), C ≠ T := by
      rcases hTmem with h | h
      · exact ⟨B, Or.inr rfl, h ▸ hAB.symm⟩
      · exact ⟨A, Or.inl rfl, (mem_singleton_iff.1 h) ▸ hAB⟩
    have hCle : ¬C ≤ T := fun h => by
      have := faceRank_lt hP (lt_of_le_of_ne h hCT)
      rw [hdim C hC, hdim T hTmem] at this
      exact this.false
    have hC' := hC
    rw [← hIoo] at hC'
    refine Nerve.contractibleSpace_realization_orderComplex_of_forall_le
      (⟨C, hCle, hC'.2.ne⟩ : {F : FaceLattice P // ¬F ≤ T ∧ F ≠ ⊤}) fun F => ?_
    have hF : F.1 ∈ ({A, B} : Set (FaceLattice P)) := by
      rw [← hIoo]
      refine ⟨bot_lt_iff_ne_bot.2 fun h => F.2.1 (h ▸ bot_le), lt_top_iff_ne_top.2 F.2.2⟩
    have hFT : F.1 ≠ T := fun h => F.2.1 h.le
    have hFC : F.1 = C := by
      rcases hTmem with rfl | rfl <;> rcases hC with rfl | rfl <;> rcases hF with h | h <;>
        first | exact h | exact absurd h hFT | exact absurd rfl hCT
    exact hFC.le
  · obtain ⟨d, hd'⟩ : ∃ d, affineDim P = d + 1 := ⟨affineDim P - 1, by omega⟩
    let T' : ProperFace P := iooEquivProperFace P
      ⟨T, bot_lt_iff_ne_bot.2 hT0, lt_top_iff_ne_top.2 hT1⟩
    have hX := contractibleSpace_orderComplex_ne (k := d) (by omega)
      (isCombinatorialSphere_properFace hP hd') T'
    have := Fact.mk hP
    have : Finite (ProperFace P) := Finite.of_equiv _ (iooEquivProperFace P).toEquiv
    let ψ : {F : FaceLattice P // ¬F ≤ T ∧ F ≠ ⊤} →o {F : ProperFace P // F ≠ T'} :=
      { toFun := fun F => ⟨⟨F.1.1, F.1.2, FaceLattice.ne_bot_iff.1 fun h => F.2.1 (h ▸ bot_le),
          fun h => F.2.2 (Subtype.ext h)⟩, fun h => F.2.1 (Eq.le (Subtype.ext (congrArg (fun G => G.1) h)))⟩
        monotone' := fun _ _ h => h }
    obtain ⟨e, -⟩ := Nerve.exists_homotopyEquiv_orderComplexMap_of_ge ψ fun G => by
      let G' : FaceLattice P := ⟨G.1.1, G.1.2.1⟩
      have hG0 : G' ≠ ⊥ := FaceLattice.ne_bot_iff.2 G.1.2.2.1
      have hG1 : G' ≠ ⊤ := fun h => G.1.2.2.2 (congrArg Subtype.val h)
      by_cases hGT : G' ≤ T
      · have hlt : G' < T := lt_of_le_of_ne hGT fun h =>
          G.2 (Subtype.ext (congrArg (fun F : FaceLattice P => F.1) h))
        refine contractibleSpace_of_orderIso ?_ (ge_of_avoid hP ih hG0 hlt hT1)
        exact
          { toFun := fun F => ⟨⟨F.1, F.2.2⟩, F.2.1⟩
            invFun := fun F => ⟨F.1.1, F.2, F.1.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := Iff.rfl }
      · have : OrderBot {F : {F : FaceLattice P // ¬F ≤ T ∧ F ≠ ⊤} // G ≤ ψ F} :=
          { bot := ⟨⟨G', hGT, hG1⟩, le_rfl⟩
            bot_le := fun F => F.2 }
        exact PaperLib.AbstractSimplicialComplex.contractibleSpace_realization_orderComplex_of_orderBot
    exact e.contractibleSpace

end Step

private theorem avoid_euclidean (r : ℕ) : ∀ (n : ℕ) (Q : Set (EuclideanSpace ℝ (Fin n))),
    IsPolytope Q → faceRank Q < r → Avoid Q := by
  induction r with
  | zero => exact fun _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ r ih =>
    exact fun n Q hQ hr => avoid_step hQ fun m R hR hlt => ih m R hR (by omega)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}

/-- **The proper faces of a polytope that are not contained in a face `T`**, other than `∅` and the
polytope, form a contractible poset. -/
theorem contractibleSpace_not_le (hP : IsPolytope P) {T : FaceLattice P} (hT0 : T ≠ ⊥)
    (hT1 : T ≠ ⊤) :
    ContractibleSpace (orderComplex {F : FaceLattice P // ¬F ≤ T ∧ F ≠ ⊤}).Realization :=
  avoid_step hP (avoid_euclidean _) T hT0 hT1

/-- The proper faces that contain a nonempty face `A ⊂ T` and are not contained in `T` form a
contractible poset. -/
theorem contractibleSpace_ge_not_le (hP : IsPolytope P) {A T : FaceLattice P} (hA : A ≠ ⊥)
    (hAT : A < T) (hT : T ≠ ⊤) :
    ContractibleSpace (orderComplex {F : FaceLattice P // A ≤ F ∧ ¬F ≤ T ∧ F ≠ ⊤}).Realization :=
  ge_of_avoid hP (avoid_euclidean _) hA hAT hT

end TopComb.Polytopes
