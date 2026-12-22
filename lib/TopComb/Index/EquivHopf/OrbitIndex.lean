module

public import TopComb.Index.OrientationCalculus
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Topology.Algebra.MulAction

/-!
# Orientation characters and an equivariant map with a single orbit as fibre

The degree of any proper equivariant map vanishes if the two actions have different
orientation characters. When they agree, the local indices are constant along orbits.
A finite orbit fibre therefore gives the index formula of Kushkuley–Balanov, Remark 1.1.
-/

@[expose] public section

noncomputable section

open Module Set Topology TauCeti TopComb.OrientationCalculus

namespace TopComb.EquivHopf

variable {M N E F : Type} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
  [TopologicalSpace N] [T2Space N] [ConnectedSpace N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  {n : ℕ} (oM : HomologicalOrientation M E n) (oN : HomologicalOrientation N F n)
  (hE : finrank ℝ E = n) (hF : finrank ℝ F = n)

include hF in
/-- The sign of a homeomorphism is its degree. -/
theorem degree_homeomorph (e : M ≃ₜ N) :
    oM.degree oN hE e = 1 ∨ oM.degree oN hE e = -1 := by
  obtain ⟨x⟩ := ConnectedSpace.toNonempty (α := M)
  rw [← oM.localDegree_eq_degree oN hE hF (f := (e : C(M, N))) e.isProperMap (e x)]
  exact localDegree_homeomorph_eq_one_or oM oN hE hF e x

/-- The degree of a self-homeomorphism can be computed at any point. -/
theorem degree_eq_localIndex_homeomorph (e : M ≃ₜ M) (x : M) :
    oM.degree oM hE e = oM.localIndex oM e x := by
  rw [← oM.localDegree_eq_degree oM hE hE (f := (e : C(M, M))) e.isProperMap (e x)]
  exact oM.localDegree_eq_localIndex oM hE hE _ (by
    ext y
    change e y = e x ↔ y = x
    exact e.injective.eq_iff)

variable (G : Type*) [Group G] [MulAction G M] [ContinuousConstSMul G M]

/-- The orientation homomorphism of an action by homeomorphisms. -/
def orientationCharacter : G →* ℤˣ where
  toFun g := (Int.isUnit_iff.mpr (degree_homeomorph oM oM hE hE (Homeomorph.smul g))).unit
  map_one' := by
    apply Units.ext
    change oM.degree oM hE (Homeomorph.smul (α := M) (1 : G)) = 1
    have he : (Homeomorph.smul (α := M) (1 : G) : C(M, M)) = ContinuousMap.id M :=
      ContinuousMap.ext fun x => one_smul G x
    rw [he, oM.degree_id]
  map_mul' a b := by
    apply Units.ext
    let A := Homeomorph.smul (α := M) a
    let B := Homeomorph.smul (α := M) b
    change oM.degree oM hE (Homeomorph.smul (α := M) (a * b)) =
      oM.degree oM hE A * oM.degree oM hE B
    have he : (Homeomorph.smul (α := M) (a * b) : C(M, M)) = (A : C(M, M)).comp B :=
      ContinuousMap.ext fun x => mul_smul a b x
    rw [he]
    exact oM.degree_comp oM oM hE hE hE A.isProperMap B.isProperMap

variable [MulAction G N] [ContinuousConstSMul G N]

/-- Concordance of the two orientation homomorphisms. -/
def Concordant : Prop := orientationCharacter oM hE G = orientationCharacter oN hF G

variable {G}

/-- An equivariant map of nonzero degree forces concordant orientation characters. -/
theorem degree_eq_zero_of_not_concordant {f : C(M, N)} (hf : IsProperMap f)
    (he : ∀ g : G, ∀ x, f (g • x) = g • f x) (hn : ¬ Concordant oM oN hE hF G) :
    oM.degree oN hE f = 0 := by
  by_contra h
  apply hn
  apply MonoidHom.ext
  intro g
  apply Units.ext
  let A := Homeomorph.smul (α := M) g
  let B := Homeomorph.smul (α := N) g
  change oM.degree oM hE A = oN.degree oN hF B
  have hh : f.comp A = (B : C(N, N)).comp f := ContinuousMap.ext (he g)
  apply mul_right_cancel₀ h
  rw [mul_comm, ← oM.degree_comp oM oN hE hE hF (f := A) hf A.isProperMap,
    hh, oM.degree_comp oN oN hE hF hF B.isProperMap hf]

/-- For concordant actions the local index is constant along every orbit. -/
theorem localIndex_smul_of_concordant {f : C(M, N)} (he : ∀ g : G, ∀ x, f (g • x) = g • f x)
    (hc : Concordant oM oN hE hF G) (g : G) (x : M) :
    oM.localIndex oN f (g • x) = oM.localIndex oN f x := by
  let A := Homeomorph.smul (α := M) g
  let B := Homeomorph.smul (α := N) g
  have hm : oM.degree oM hE A = oN.degree oN hF B :=
    congrArg (fun c : G →* ℤˣ => (c g : ℤ)) hc
  have hk : (oM.comap A.isOpenEmbedding).localIndex (oN.comap B.isOpenEmbedding) f x =
      oM.localIndex oN f (g • x) :=
    HomologicalOrientation.localIndex_comap hF oM oN A.isOpenEmbedding B.isOpenEmbedding
      (Filter.Eventually.of_forall (he g))
  rw [← hk]
  rw [degree_eq_localIndex_homeomorph oM hE A x,
    degree_eq_localIndex_homeomorph oN hF B (f x)] at hm
  have hd := degree_homeomorph oM oM hE hE A
  rw [degree_eq_localIndex_homeomorph oM hE A x] at hd
  rcases hd with h | h
  · rw [comap_eq_self_of_localIndex oM hE A.isOpenEmbedding x h,
      comap_eq_self_of_localIndex oN hF B.isOpenEmbedding (f x) (hm.symm.trans h)]
  · rw [comap_eq_neg_of_localIndex oM hE A.isOpenEmbedding x h,
      comap_eq_neg_of_localIndex oN hF B.isOpenEmbedding (f x) (hm.symm.trans h),
      HomologicalOrientation.localIndex_neg_left oM (-oN) hF,
      HomologicalOrientation.localIndex_neg_right oM oN hF, neg_neg]

/-- A single finite orbit as fibre gives a formula including nontrivial stabilizers.
The acting group itself can be infinite. -/
theorem degree_eq_card_orbit_mul {f : C(M, N)} (hf : IsProperMap f)
    (he : ∀ g : G, ∀ x, f (g • x) = g • f x) (hc : Concordant oM oN hE hF G)
    {q : M} {y : N} (hq : f ⁻¹' {y} = MulAction.orbit G q)
    (hfin : (MulAction.orbit G q).Finite) :
    oM.degree oN hE f = (Nat.card (G ⧸ MulAction.stabilizer G q) : ℤ) * oM.localIndex oN f q := by
  have h : (f ⁻¹' {y}).Finite := hq.symm ▸ hfin
  rw [oM.degree_eq_sum_localIndex oN hE hF hf h]
  have hcard : h.toFinset.card = Nat.card (G ⧸ MulAction.stabilizer G q) := by
    rw [← ncard_eq_toFinset_card _ h, hq]
    exact Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G q)
  rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := h.mem_toFinset.mp hx
  rw [hq] at hx'
  obtain ⟨g, rfl⟩ := hx'
  exact localIndex_smul_of_concordant oM oN hE hF he hc g q

end TopComb.EquivHopf
