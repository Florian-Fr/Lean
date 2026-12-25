module

public import TopComb.Index.FixedSetOrientation.EmbeddingIndex
public import TopComb.Index.FixedSetOrientation.UnitSpheres
public import TopComb.Index.OrbitDegreeCorollaries.Collapse
public import TopComb.Index.PrimeDegree.FixedSetDegrees

/-!
# Equivariant embeddings of representations of `p`-groups and their fixed vectors

Let `Γ` be a finite `p`-group, `p` odd, let `T` be an orthogonal representation of `Γ`, and let `h`
be an equivariant open embedding of `T` into itself. If `T^Γ ≠ 0`, the map `h` respects the
orientation of `T` near a fixed vector if and only if its restriction to `T^Γ` respects the
orientation of `T^Γ`. For linear maps this holds since the nontrivial irreducible real
representations of `Γ` have complex structures. For the proof of the general case `T` is embedded
into the unit sphere `S` of `ℝ ⊕ T` by the inverse of the stereographic projection. The collapses of
`S` onto the images of `T` and of `h(T)` are equivariant, and the local indices of `h` on `T` and on
`T^Γ` are the products of their degrees on `S` and on `S^Γ`. The degrees of all equivariant maps
satisfy `deg f ≡ α deg f^Γ` modulo `p`, with one integer `α`.

* `TopComb.OrbitDegree.restrictFixed`: the restriction to the fixed vectors;
* `TopComb.OrbitDegree.localIndex_restrictFixed`: the equality of the local indices.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction

namespace TopComb.OrbitDegree

variable {Γ : Type*} [Group Γ] {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  {θ : Γ →* (T ≃ₗᵢ[ℝ] T)}

/-- **The restriction of an equivariant map to the fixed vectors.** -/
def restrictFixed (K : Subgroup Γ) (h : C(T, T)) (he : ∀ g t, h (θ g t) = θ g (h t)) :
    C(fixedVec θ K, fixedVec θ K) where
  toFun t := ⟨h t, fun g hg => by rw [← he, t.2 g hg]⟩
  continuous_toFun := by fun_prop

theorem coe_restrictFixed (K : Subgroup Γ) (h : C(T, T)) (he : ∀ g t, h (θ g t) = θ g (h t))
    (t : fixedVec θ K) : (restrictFixed K h he t : T) = h t := rfl

variable [FiniteDimensional ℝ T]

omit [FiniteDimensional ℝ T] in
/-- The inverse of the stereographic projection is an open embedding. -/
theorem isOpenEmbedding_invStereo : IsOpenEmbedding (invStereo : T → _) := by
  let θ₀ : Unit →* (T ≃ₗᵢ[ℝ] T) := 1
  have h₀ (t : T) : t ∈ fixedVec θ₀ ⊤ := fun _ _ => rfl
  have h₁ (t : WithLp 2 (ℝ × T)) : t ∈ fixedVec (suspensionRep θ₀) ⊤ := fun _ _ => rfl
  let l : T ≃ₜ fixedVec θ₀ ⊤ :=
    { toFun := fun t => ⟨t, h₀ t⟩
      invFun := fun t => t
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let l' : sphere (0 : fixedVec (suspensionRep θ₀) ⊤) 1 ≃ₜ sphere (0 : WithLp 2 (ℝ × T)) 1 :=
    { toFun := fun t => ⟨(t : fixedVec (suspensionRep θ₀) ⊤), mem_sphere_zero_iff_norm.mpr
        (mem_sphere_zero_iff_norm.mp t.2)⟩
      invFun := fun t => ⟨⟨t, h₁ t⟩, mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp t.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact l'.isOpenEmbedding.comp ((isOpenEmbedding_fixedInvStereo θ₀ ⊤).comp l.isOpenEmbedding)

variable (θ) in
/-- The linear chart of the unit sphere of `ℝ ⊕ T` given by an equivariant open embedding `h` of `T`
into itself, followed by the inverse of the stereographic projection. -/
def stereoTube {h : C(T, T)} (hh : IsOpenEmbedding h) (he : ∀ g t, h (θ g t) = θ g (h t)) :
    letI := sphereAction (suspensionRep θ)
    LinearTube (sphere (0 : WithLp 2 (ℝ × T)) 1) T (⊤ : Subgroup Γ) (invStereo (h 0)) :=
  letI := sphereAction (suspensionRep θ)
  { rep := θ.comp (Subgroup.topEquiv (G := Γ)).toMonoidHom
    e := invStereo.comp h
    isOpenEmbedding := isOpenEmbedding_invStereo.comp hh
    apply_zero := rfl
    apply_smul := fun g t => Subtype.ext (by
      change (invStereo (h (θ g t)) : WithLp 2 (ℝ × T)) = suspensionRep θ g (invStereo (h t))
      rw [he, invStereo_rep]) }

variable (θ) in
/-- The collapse of the unit sphere of `ℝ ⊕ T` onto the image of the chart `stereoTube`. -/
def stereoCollapse {h : C(T, T)} (hh : IsOpenEmbedding h) (he : ∀ g t, h (θ g t) = θ g (h t)) :
    C(sphere (0 : WithLp 2 (ℝ × T)) 1, sphere (0 : WithLp 2 (ℝ × T)) 1) :=
  letI := sphereAction (suspensionRep θ)
  (stereoTube θ hh he).collapse

section

variable {h : C(T, T)} (hh : IsOpenEmbedding h) (he : ∀ g t, h (θ g t) = θ g (h t))

theorem isEquiv_stereoCollapse :
    letI := sphereAction (suspensionRep θ)
    IsEquiv (suspensionRep θ) (stereoCollapse θ hh he) :=
  letI := sphereAction (suspensionRep θ)
  fun g x => (stereoTube θ hh he).isEquiv_collapse g x

theorem stereoCollapse_apply (t : T) : stereoCollapse θ hh he (invStereo (h t)) = invStereo t :=
  letI := sphereAction (suspensionRep θ)
  (stereoTube θ hh he).collapse_e t

theorem eq_of_stereoCollapse_eq {x : sphere (0 : WithLp 2 (ℝ × T)) 1} {t : T}
    (hx : stereoCollapse θ hh he x = invStereo t) : x = invStereo (h t) := by
  let _ := sphereAction (suspensionRep θ)
  by_cases h₁ : x ∈ range (stereoTube θ hh he).e
  · obtain ⟨s, rfl⟩ := h₁
    have h₂ : invStereo s = invStereo t := (stereoCollapse_apply hh he s).symm.trans hx
    rw [isOpenEmbedding_invStereo.injective h₂]
    rfl
  · exact (invStereo_ne_stereoPole t
      (hx.symm.trans ((stereoTube θ hh he).collapse_of_notMem h₁))).elim

/-- **Local indices and degrees of collapses.** Let `P` be homeomorphic to `T^K`, and let `k` be the
map which corresponds to the restriction of `h` to `T^K`. The local index of `k` is the product of
the degrees of the collapses for the identity and for `h` on the `K`-fixed points. -/
theorem localIndex_eq_deg_mul_deg {K : Subgroup Γ} {P : Type} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] (l : P ≃ₜ fixedVec θ K) {k : C(P, P)}
    (hk : IsOpenEmbedding k) (hkl : ∀ x, (l (k x) : T) = h (l x)) :
    letI := sphereAction (suspensionRep θ)
    ∀ (r : FixedRow (suspensionRep θ) (sphere (0 : WithLp 2 (ℝ × T)) 1) K)
      (o : HomologicalOrientation P P (r.m + 1)) (_ : finrank ℝ P = r.m + 1) (u : P),
      o.localIndex o k u =
        r.deg (stereoCollapse θ (h := ContinuousMap.id T) .id fun _ _ => rfl)
          (isEquiv_stereoCollapse _ _) *
        r.deg (stereoCollapse θ hh he) (isEquiv_stereoCollapse _ _) := by
  let _ := sphereAction (suspensionRep θ)
  have := continuousConstSMul_sphereAction (suspensionRep θ)
  intro r o hP u
  have := r.connectedSpace
  have : ConnectedSpace (sphere (0 : fixedVec (suspensionRep θ) K) 1) :=
    BoundaryDegree.connectedSpace_sphere (m := r.m)
  let e := fixedSphereEquiv (ρ := suspensionRep θ) (fun _ _ => rfl) K
  let a : C(P, sphere (0 : fixedVec (suspensionRep θ) K) 1) :=
    ⟨fun x => fixedInvStereo θ K (l x),
      (isOpenEmbedding_fixedInvStereo θ K).continuous.comp l.continuous⟩
  have ha : IsOpenEmbedding a := (isOpenEmbedding_fixedInvStereo θ K).comp l.isOpenEmbedding
  let b : C(P, fixedSubMulAction K (sphere (0 : WithLp 2 (ℝ × T)) 1)) :=
    ⟨fun x => e.symm (a x), by fun_prop⟩
  have hb : IsOpenEmbedding b := e.symm.isOpenEmbedding.comp ha
  have key {h' : C(T, T)} (hh' : IsOpenEmbedding h') (he' : ∀ g t, h' (θ g t) = θ g (h' t))
      {x z : P} (hz : (l z : T) = h' (l x)) :
      fixedMap K (stereoCollapse θ hh' he') (isEquiv_stereoCollapse _ _) ⁻¹' {a x} = {b z} := by
    have h₁ : (b z : sphere (0 : WithLp 2 (ℝ × T)) 1) = invStereo (h' (l x)) :=
      Subtype.ext (congrArg (fun t : T => (invStereo t : WithLp 2 (ℝ × T))) hz)
    ext y
    constructor
    · intro hy
      refine Subtype.ext ((eq_of_stereoCollapse_eq hh' he' (t := l x) (Subtype.ext ?_)).trans
        h₁.symm)
      exact congrArg (fun z : sphere (0 : fixedVec (suspensionRep θ) K) 1 =>
        ((z : fixedVec (suspensionRep θ) K) : WithLp 2 (ℝ × T))) hy
    · rintro rfl
      refine Subtype.ext (Subtype.ext ?_)
      change (stereoCollapse θ hh' he' (b z) : WithLp 2 (ℝ × T)) =
        (invStereo (l x : T) : WithLp 2 (ℝ × T))
      rw [h₁, stereoCollapse_apply]
  have hc {h' : C(T, T)} (hh' : IsOpenEmbedding h') (he' : ∀ g t, h' (θ g t) = θ g (h' t))
      {x z : P} (hz : (l z : T) = h' (l x)) :
      fixedMap K (stereoCollapse θ hh' he') (isEquiv_stereoCollapse _ _) (b z) = a x :=
    (key hh' he' hz).ge rfl
  exact EmbeddingIndex.localIndex_eq_degree_mul_degree o r.o r.oS hP r.finrank_eq
    finrank_euclideanSpace_fin hb ha hk
    (φ₀ := fixedMap K _ (isEquiv_stereoCollapse (θ := θ) (h := ContinuousMap.id T) .id
      fun _ _ => rfl)) (φ := fixedMap K _ (isEquiv_stereoCollapse hh he))
    (ContinuousMap.ext fun x => hc (h' := ContinuousMap.id T) .id (fun _ _ => rfl) rfl)
    (ContinuousMap.ext fun x => hc hh he (hkl x))
    (key (h' := ContinuousMap.id T) .id (fun _ _ => rfl) rfl) (key hh he (hkl u))

omit [FiniteDimensional ℝ T] in
include hh in
/-- The restriction of an equivariant open embedding to the fixed vectors is an open embedding. -/
theorem isOpenEmbedding_restrictFixed (K : Subgroup Γ) :
    IsOpenEmbedding (restrictFixed K h he) := by
  refine ⟨IsEmbedding.subtypeVal.of_comp_iff.mp (hh.isEmbedding.comp IsEmbedding.subtypeVal), ?_⟩
  convert hh.isOpen_range.preimage (continuous_subtype_val (p := (· ∈ fixedVec θ K)))
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, rfl⟩
  · rintro ⟨t, ht⟩
    exact ⟨⟨t, fun g hg => hh.injective (by rw [he, ht, x.2 g hg])⟩, Subtype.ext ht⟩

include hh in
/-- **Equivariant embeddings and orientations.** Let `Γ` be a finite `p`-group, `p` odd, and let `h`
be an equivariant open embedding of the orthogonal representation `T` into itself. If `T^Γ ≠ 0`, the
local index of `h` at a fixed vector is the local index of its restriction to the fixed vectors. -/
theorem localIndex_restrictFixed [Finite Γ] {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hΓ : IsPGroup p Γ) {n m : ℕ} (hn : finrank ℝ T = n) (hm : finrank ℝ (fixedVec θ ⊤) = m + 1)
    (o : HomologicalOrientation T T n)
    (o' : HomologicalOrientation (fixedVec θ ⊤) (fixedVec θ ⊤) (m + 1)) (u : fixedVec θ ⊤) :
    o.localIndex o h u = o'.localIndex o' (restrictFixed ⊤ h he) u := by
  let _ := sphereAction (suspensionRep θ)
  have := continuousConstSMul_sphereAction (suspensionRep θ)
  have h₀ : fixedVec θ ⊥ = ⊤ := eq_top_iff.mpr fun v _ g hg => by
    rw [Subgroup.mem_bot.mp hg, map_one]
    rfl
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h₁ => ?_
    have h₂ := (fixedVec θ ⊤).finrank_le
    omega
  have hbot : finrank ℝ (fixedVec (suspensionRep θ) ⊥) = n + 1 + 1 := by
    rw [finrank_fixedVec_suspensionRep, h₀, finrank_top, hn]
  have htop : finrank ℝ (fixedVec (suspensionRep θ) ⊤) = m + 1 + 1 := by
    rw [finrank_fixedVec_suspensionRep, hm]
  obtain ⟨r⟩ := nonempty_fixedRow_sphere (suspensionRep θ) (suspensionRep θ) ⊥ hbot hbot
  obtain ⟨r'⟩ := nonempty_fixedRow_sphere (suspensionRep θ) (suspensionRep θ) ⊤ htop htop
  obtain rfl : n = r.m := by
    have := r.fact.out
    omega
  obtain rfl : m = r'.m := by
    have := r'.fact.out
    omega
  let l : T ≃ₜ fixedVec θ ⊥ :=
    { toFun := fun t => ⟨t, h₀.ge trivial⟩
      invFun := fun t => t
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have e₁ := localIndex_eq_deg_mul_deg hh he l hh (fun _ => rfl) r o hn u
  have e₂ := localIndex_eq_deg_mul_deg hh he (Homeomorph.refl _)
    (isOpenEmbedding_restrictFixed hh he ⊤) (fun _ => rfl) r' o' hm u
  have e₃ := localIndex_eq_deg_mul_deg (θ := θ) (h := ContinuousMap.id T) .id (fun _ _ => rfl) l
    (k := ContinuousMap.id T) .id (fun _ => rfl) r o hn u
  have e₄ := localIndex_eq_deg_mul_deg (θ := θ) (h := ContinuousMap.id T) .id (fun _ _ => rfl)
    (Homeomorph.refl (fixedVec θ ⊤)) (k := ContinuousMap.id _) .id (fun _ => rfl) r' o' hm u
  rw [o.localIndex_id hn] at e₃
  rw [o'.localIndex_id hm] at e₄
  obtain ⟨α, hα⟩ := exists_degree_modEq_mul hΓ (isLocallyLinear_sphereAction (suspensionRep θ))
    (fun x => dimLE_of_coveringDim_le (ρ := suspensionRep θ) (fun _ _ => rfl) le_rfl) r r'
  have s₁ := EmbeddingIndex.localIndex_eq_one_or o o hn hh (u : T)
  have s₂ := EmbeddingIndex.localIndex_eq_one_or o' o' hm (isOpenEmbedding_restrictFixed hh he ⊤) u
  have f₁ := hα _ (isEquiv_stereoCollapse (θ := θ) (h := ContinuousMap.id T) .id fun _ _ => rfl)
  have f₂ := hα _ (isEquiv_stereoCollapse hh he)
  have hα2 : α * α ≡ 1 [ZMOD p] := by
    have h₁ := f₁.mul f₁
    rw [← e₃, mul_mul_mul_comm, ← e₄, mul_one] at h₁
    exact h₁.symm
  have h₁ : o.localIndex o h u ≡ o'.localIndex o' (restrictFixed ⊤ h he) u [ZMOD p] := by
    have h₁ := f₁.mul f₂
    rw [mul_mul_mul_comm] at h₁
    rw [e₁, e₂]
    refine h₁.trans ((hα2.mul_right _).trans ?_)
    rw [one_mul]
  have hp' : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le hp.symm
  obtain ⟨c, hc⟩ := h₁.dvd
  rcases s₁ with s₁ | s₁ <;> rcases s₂ with s₂ | s₂ <;> rw [s₁, s₂] at hc ⊢
  all_goals
    have h₃ : (p : ℤ) ∣ 2 := by
      first
      | exact ⟨c, by linarith⟩
      | exact ⟨-c, by linarith⟩
    have h₄ := Int.le_of_dvd two_pos h₃
    omega

end

end TopComb.OrbitDegree
