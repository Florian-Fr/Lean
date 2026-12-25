module

public import TopComb.Index.OrbitDegree.OrbitInduction
public import TopComb.TransformationGroups.Extension
public import Mathlib.Topology.TietzeExtension
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Equivariant homotopies on closed invariant sets

Let a compact group `G` act on a compact Hausdorff space `M` and by linear isometries on `V`. If the
restrictions of two equivariant maps `φ ψ : M → S(V)` to a closed invariant set `N` are
equivariantly homotopic as maps to `S(V)`, there is an equivariant homotopy from `φ` to `ψ` in `V`
without zeros on `N`. The homotopy is obtained from the Tietze–Gleason theorem.

* `TopComb.OrbitDegreeCompact.related_of_homotopy`.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module MulAction

namespace TopComb.OrbitDegreeCompact

open OrbitDegree

local notation "I" => unitInterval

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {M V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MulAction G M]
  [ContinuousSMul G M] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)}

/-- **Extension of equivariant homotopies.** Two equivariant maps to the unit sphere of `V` which
are equivariantly homotopic on the closed invariant set `N` are related on `N`. -/
theorem related_of_homotopy (hρ : Continuous fun p : G × V => ρ p.1 p.2)
    {φ ψ : C(M, sphere (0 : V) 1)} (hφ : IsEquiv ρ φ) (hψ : IsEquiv ρ ψ) {N : Set M}
    (hN : IsClosed N) (hNi : ∀ g : G, ∀ x ∈ N, g • x ∈ N) (F : C(N × I, sphere (0 : V) 1))
    (hF : ∀ (g : G) (x : N) s, (F (⟨g • (x : M), hNi g x x.2⟩, s) : V) = ρ g (F (x, s)))
    (h₀ : ∀ x : N, F (x, 0) = φ x) (h₁ : ∀ x : N, F (x, 1) = ψ x) : Related ρ N φ ψ := by
  classical
  let L : C(M × I, V) :=
    ⟨fun p => (1 - (p.2 : ℝ)) • (φ p.1 : V) + (p.2 : ℝ) • (ψ p.1 : V), by fun_prop⟩
  have hL (g : G) (x : M) (s : I) : L (g • x, s) = ρ g (L (x, s)) := by
    change (1 - (s : ℝ)) • (φ (g • x) : V) + (s : ℝ) • (ψ (g • x) : V) =
      ρ g ((1 - (s : ℝ)) • (φ x : V) + (s : ℝ) • (ψ x : V))
    rw [hφ, hψ, map_add, map_smul, map_smul]
  have hL0 (x : M) : L (x, 0) = φ x := by
    change (1 - (0 : ℝ)) • (φ x : V) + (0 : ℝ) • (ψ x : V) = _
    rw [sub_zero, one_smul, zero_smul, add_zero]
  have hL1 (x : M) : L (x, 1) = ψ x := by
    change (1 - (1 : ℝ)) • (φ x : V) + (1 : ℝ) • (ψ x : V) = _
    rw [sub_self, one_smul, zero_smul, zero_add]
  let f : M × I → V := fun p => if h : p.1 ∈ N then F (⟨p.1, h⟩, p.2) else L p
  have hfN (x : M) (hx : x ∈ N) (s : I) : f (x, s) = F (⟨x, hx⟩, s) := dite_eq_left hx
  have hfL (p : M × I) (hp : p.2 = 0 ∨ p.2 = 1) : f p = L p := by
    obtain ⟨x, s⟩ := p
    by_cases hx : x ∈ N
    · rw [hfN x hx]
      rcases hp with rfl | rfl
      · rw [h₀, hL0]
      · rw [h₁, hL1]
    · exact dite_eq_right hx
  let A₁ : Set (M × I) := {p | p.1 ∈ N}
  let A₂ : Set (M × I) := {p | p.2 = 0 ∨ p.2 = 1}
  have hA₁ : IsClosed A₁ := hN.preimage continuous_fst
  have hA₂ : IsClosed A₂ := (isClosed_eq continuous_snd continuous_const).union
    (isClosed_eq continuous_snd continuous_const)
  have hc₁ : ContinuousOn f A₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : A₁.domRestrict f = fun p : A₁ => (F (⟨p.1.1, p.2⟩, p.1.2) : V) :=
      funext fun p => hfN p.1.1 p.2 p.1.2
    rw [h]
    fun_prop
  have hc₂ : ContinuousOn f A₂ := L.continuous.continuousOn.congr fun p hp => hfL p hp
  have hc := hc₁.union_of_isClosed hc₂ hA₁ hA₂
  -- averaging of an extension in coordinates
  let b := finBasis ℝ V
  let m : G →* Matrix (Fin (finrank ℝ V)) (Fin (finrank ℝ V)) ℝ :=
    { toFun := fun g => LinearMap.toMatrix b b (ρ g).toLinearEquiv.toLinearMap
      map_one' := by
        have h : (ρ 1).toLinearEquiv.toLinearMap = LinearMap.id := by rw [map_one]; rfl
        rw [h, LinearMap.toMatrix_id]
      map_mul' := fun g h => by
        have h' : (ρ (g * h)).toLinearEquiv.toLinearMap =
            (ρ g).toLinearEquiv.toLinearMap ∘ₗ (ρ h).toLinearEquiv.toLinearMap := by
          rw [map_mul]; rfl
        rw [h', LinearMap.toMatrix_comp b b b] }
  have hmv (g : G) (v : V) : Matrix.mulVec (m g) (b.equivFun v) = b.equivFun (ρ g v) :=
    LinearMap.toMatrix_mulVec_repr b b (ρ g).toLinearEquiv.toLinearMap v
  have hb : Continuous b.equivFun := LinearMap.continuous_of_finiteDimensional
    b.equivFun.toLinearMap
  have hb' : Continuous b.equivFun.symm := LinearMap.continuous_of_finiteDimensional
    b.equivFun.symm.toLinearMap
  obtain ⟨E, hE⟩ := ContinuousMap.exists_restrict_eq (hA₁.union hA₂)
    (⟨fun p => b.equivFun ((A₁ ∪ A₂).domRestrict f p),
      hb.comp (continuousOn_iff_continuous_domRestrict.mp hc)⟩ :
        C(↥(A₁ ∪ A₂), Fin (finrank ℝ V) → ℝ))
  have hE' (p : M × I) (hp : p ∈ A₁ ∪ A₂) : E p = b.equivFun (f p) :=
    DFunLike.congr_fun hE ⟨p, hp⟩
  have hm : Continuous m := continuous_matrix fun i j => by
    have h (g : G) : m g i j = b.equivFun (ρ g (b j)) i := LinearMap.toMatrix_apply b b _ i j
    simp_rw [h]
    exact (continuous_apply i).comp (hb.comp (hρ.comp (continuous_id.prodMk continuous_const)))
  let _ : MulAction G I :=
    { smul := fun _ s => s
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  have : ContinuousSMul G I := ⟨continuous_snd⟩
  obtain ⟨Q, hQ, hQA⟩ := exists_equivariant_extension_of_continuousMap m hm (A := A₁ ∪ A₂)
    E (by
      rintro g ⟨x, s⟩ hp
      change E (g • x, s) = Matrix.mulVec (m g) (E (x, s))
      have hp' : ((g • x, s) : M × I) ∈ A₁ ∪ A₂ := hp.imp (fun h => hNi g x h) id
      rw [hE' _ hp, hE' _ hp', hmv]
      congr 1
      by_cases hx : x ∈ N
      · rw [hfN x hx, hfN _ (hNi g x hx)]
        exact hF g ⟨x, hx⟩ s
      · have hs : s = 0 ∨ s = 1 := hp.resolve_left hx
        rw [hfL _ hs, hfL (x, s) hs, hL])
  have hval (p : M × I) (hp : p ∈ A₁ ∪ A₂) : b.equivFun.symm (Q p) = f p := by
    rw [hQA p hp, hE' p hp, LinearEquiv.symm_apply_apply]
  refine ⟨⟨fun p => b.equivFun.symm (Q p), hb'.comp Q.continuous⟩, fun g x s => ?_, fun x => ?_,
    fun x => ?_, fun x hx s => ?_⟩
  · change b.equivFun.symm (Q (g • (x, s))) = ρ g (b.equivFun.symm (Q (x, s)))
    rw [LinearEquiv.symm_apply_eq, ← hmv, LinearEquiv.apply_symm_apply, hQ]
  · exact (hval _ (Or.inr (Or.inl rfl))).trans ((hfL _ (Or.inl rfl)).trans (hL0 x))
  · exact (hval _ (Or.inr (Or.inr rfl))).trans ((hfL _ (Or.inr rfl)).trans (hL1 x))
  · have h := (hval (x, s) (Or.inl hx)).trans (hfN x hx s)
    exact h ▸ ne_zero_of_mem_unit_sphere _

end TopComb.OrbitDegreeCompact
