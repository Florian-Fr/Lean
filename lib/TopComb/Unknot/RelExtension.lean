module

public import TopComb.Unknot.ConeTrick
public import TopComb.Unknot.CubeChart
public import TopComb.Unknot.ExpansionTools
public import TopComb.PLMfd.Join
public import TauCeti.Topology.PL.Product

@[expose] public section

/-!
# Extensions of ball-pair homeomorphisms rel boundary (junction cap, part (i))

The cross-polytope `crossBall (n + c)` is the join of the flat ball `crossBall n` (first `n`
coordinates) with the normal sphere `crossSphere c` (last `c` coordinates): a point `(a, b)` with
`|a|₁ + |b|₁ ≤ 1` is `(1 − t) a′ + t b′` with `t = |b|₁`. So a PL self-homeomorphism `f` of the flat
ball that fixes its boundary sphere extends by the join map `f * id` to a PL self-homeomorphism of
the cross-polytope that fixes the boundary sphere and is `f` on the flat ball.

## Main results

* `TopComb.exists_joinExtension`.
-/

noncomputable section

open Set TauCeti

namespace TopComb

section Join

variable {n c : ℕ}

/-- The first `n` coordinates. -/
def splitL (n c : ℕ) : (Fin (n + c) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd c i)

/-- The last `c` coordinates. -/
def splitR (n c : ℕ) : (Fin (n + c) → ℝ) →L[ℝ] (Fin c → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.natAdd n i)

/-- `(a, b, t) ↦ (a, b)`, as a vector of `ℝ^(n + c)`. -/
def appendLM (n c : ℕ) : ((Fin n → ℝ) × (Fin c → ℝ) × ℝ) →ₗ[ℝ] (Fin (n + c) → ℝ) where
  toFun z := Fin.append z.1 z.2.1
  map_add' x y := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  map_smul' s x := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

theorem appendLM_apply (z : (Fin n → ℝ) × (Fin c → ℝ) × ℝ) :
    appendLM n c z = Fin.append z.1 z.2.1 := rfl

theorem l1Norm_append (a : Fin n → ℝ) (b : Fin c → ℝ) :
    l1Norm (Fin.append a b) = l1Norm a + l1Norm b := by
  simp [l1Norm, Fin.sum_univ_add]

theorem append_split (z : Fin (n + c) → ℝ) : Fin.append (splitL n c z) (splitR n c z) = z := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [splitL, splitR]

theorem splitL_append (a : Fin n → ℝ) (b : Fin c → ℝ) : splitL n c (Fin.append a b) = a := by
  funext i; simp [splitL]

theorem splitR_append (a : Fin n → ℝ) (b : Fin c → ℝ) : splitR n c (Fin.append a b) = b := by
  funext i; simp [splitR]

/-- The join coordinates `z ↦ (a, b, |b|₁)`. -/
def joinCoords (n c : ℕ) (z : Fin (n + c) → ℝ) : (Fin n → ℝ) × (Fin c → ℝ) × ℝ :=
  (splitL n c z, splitR n c z, l1Norm (splitR n c z))

theorem isPLOn_joinCoords (s : Set (Fin (n + c) → ℝ)) : TauCeti.IsPLOn (joinCoords n c) s := by
  refine (isPLOn_continuousAffineMap (splitL n c).toContinuousAffineMap s).prodMk
    ((isPLOn_continuousAffineMap (splitR n c).toContinuousAffineMap s).prodMk ?_)
  exact (isPLOn_l1Norm univ).comp
    (isPLOn_continuousAffineMap (splitR n c).toContinuousAffineMap s) (fun _ _ => mem_univ _)

theorem isPLOn_appendLM (s : Set ((Fin n → ℝ) × (Fin c → ℝ) × ℝ)) : TauCeti.IsPLOn (appendLM n c) s :=
  isPLOn_continuousAffineMap (LinearMap.toContinuousLinearMap (appendLM n c)).toContinuousAffineMap s

theorem joinCoords_mem (hc : 0 < c) {z : Fin (n + c) → ℝ} (hz : z ∈ crossBall (n + c)) :
    joinCoords n c z ∈ joinSet (crossBall n) (crossSphere c) := by
  classical
  set a := splitL n c z
  set b := splitR n c z
  set t := l1Norm b
  have hab : l1Norm a + t ≤ 1 := by
    rw [mem_crossBall, ← append_split z, l1Norm_append] at hz; exact hz
  have ha0 := l1Norm_nonneg a
  have ht0 : 0 ≤ t := l1Norm_nonneg b
  obtain ⟨b₀, hb₀⟩ : (crossSphere c).Nonempty :=
    ⟨_, single_mem_crossSphere (⟨0, hc⟩ : Fin c)⟩
  refine ⟨if t = 1 then 0 else (1 - t)⁻¹ • a, ?_, if t = 0 then b₀ else t⁻¹ • b, ?_, t,
    ⟨ht0, by linarith⟩, ?_⟩
  · split_ifs with h
    · rw [mem_crossBall, l1Norm_zero]; exact zero_le_one
    · have h1 : 0 < 1 - t := lt_of_le_of_ne (by linarith) (fun h' => h (by linarith))
      rw [mem_crossBall, l1Norm_smul, abs_inv, abs_of_pos h1, inv_mul_le_iff₀ h1]
      linarith
  · split_ifs with h
    · exact hb₀
    · rw [mem_crossSphere, l1Norm_smul, abs_inv, abs_of_nonneg ht0, inv_mul_cancel₀ h]
  · show (a, b, t) = ((1 - t) • _, t • _, t)
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · show a = (1 - t) • (if t = 1 then 0 else (1 - t)⁻¹ • a)
      by_cases h : t = 1
      · rw [ite_eq_left h, smul_zero]
        have : l1Norm a = 0 := by linarith
        exact l1Norm_eq_zero_iff.1 this
      · rw [ite_eq_right h, smul_smul, mul_inv_cancel₀ (sub_ne_zero.2 (Ne.symm h)), one_smul]
    · show b = t • (if t = 0 then b₀ else t⁻¹ • b)
      by_cases h : t = 0
      · rw [ite_eq_left h, h, zero_smul]
        exact l1Norm_eq_zero_iff.1 h
      · rw [ite_eq_right h, smul_smul, mul_inv_cancel₀ h, one_smul]

theorem appendLM_mem {w : (Fin n → ℝ) × (Fin c → ℝ) × ℝ}
    (hw : w ∈ joinSet (crossBall n) (crossSphere c)) : appendLM n c w ∈ crossBall (n + c) := by
  obtain ⟨a, ha, b, hb, t, ht, rfl⟩ := hw
  rw [mem_crossBall, appendLM_apply, joinPt, l1Norm_append, l1Norm_smul, l1Norm_smul,
    abs_of_nonneg (sub_nonneg.2 ht.2), abs_of_nonneg ht.1, mem_crossSphere.1 hb]
  have := mem_crossBall.1 ha
  nlinarith [ht.1, ht.2]

theorem joinCoords_appendLM {w : (Fin n → ℝ) × (Fin c → ℝ) × ℝ}
    (hw : w ∈ joinSet (crossBall n) (crossSphere c)) : joinCoords n c (appendLM n c w) = w := by
  obtain ⟨a, -, b, hb, t, ht, rfl⟩ := hw
  simp only [joinCoords, appendLM_apply, joinPt, splitL_append, splitR_append, l1Norm_smul,
    abs_of_nonneg ht.1, mem_crossSphere.1 hb, mul_one]

theorem appendLM_joinCoords (z : Fin (n + c) → ℝ) : appendLM n c (joinCoords n c z) = z :=
  append_split z

/-- **Join extension.** A PL self-homeomorphism `f` of `crossBall n` fixing `crossSphere n`
extends to a PL self-homeomorphism of `crossBall (n + c)` that fixes `crossSphere (n + c)` and is
`f` on the flat ball `crossBall n × 0`. -/
theorem exists_joinExtension (hc : 0 < c) {f f' : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : TauCeti.IsPLOn f (crossBall n)) (hf' : TauCeti.IsPLOn f' (crossBall n))
    (hfm : MapsTo f (crossBall n) (crossBall n)) (hf'm : MapsTo f' (crossBall n) (crossBall n))
    (hinv : LeftInvOn f' f (crossBall n)) (hinv' : LeftInvOn f f' (crossBall n))
    (hfix : ∀ x ∈ crossSphere n, f x = x) :
    ∃ F F' : (Fin (n + c) → ℝ) → (Fin (n + c) → ℝ),
      TauCeti.IsPLOn F (crossBall (n + c)) ∧ TauCeti.IsPLOn F' (crossBall (n + c)) ∧
      MapsTo F (crossBall (n + c)) (crossBall (n + c)) ∧
      MapsTo F' (crossBall (n + c)) (crossBall (n + c)) ∧
      LeftInvOn F' F (crossBall (n + c)) ∧ LeftInvOn F F' (crossBall (n + c)) ∧
      (∀ z ∈ crossSphere (n + c), F z = z) ∧
      (∀ x ∈ crossBall n, F (Fin.append x 0) = Fin.append (f x) 0) := by
  set JS := joinSet (crossBall n) (crossSphere c)
  have hBc : IsCompact (crossBall n) := isCompact_crossBall n
  have hSc : IsCompact (crossSphere c) := (isCompact_crossBall c).of_isClosed_subset
    (isClosed_eq continuous_l1Norm continuous_const) crossSphere_subset_crossBall
  set jm := joinMap f (id : (Fin c → ℝ) → (Fin c → ℝ))
  set jm' := joinMap f' (id : (Fin c → ℝ) → (Fin c → ℝ))
  have hjm : TauCeti.IsPLOn jm JS := isPLOn_joinMap hf hBc (isPLOn_id _) hSc
  have hjm' : TauCeti.IsPLOn jm' JS := isPLOn_joinMap hf' hBc (isPLOn_id _) hSc
  have hjmm : MapsTo jm JS JS := mapsTo_joinMap hfm (mapsTo_id _)
  have hjmm' : MapsTo jm' JS JS := mapsTo_joinMap hf'm (mapsTo_id _)
  have hjinv : LeftInvOn jm' jm JS := leftInvOn_joinMap hinv (fun _ _ => rfl)
  have hjinv' : LeftInvOn jm jm' JS := leftInvOn_joinMap hinv' (fun _ _ => rfl)
  refine ⟨(appendLM n c ∘ jm) ∘ joinCoords n c, (appendLM n c ∘ jm') ∘ joinCoords n c,
    ((isPLOn_appendLM univ).comp hjm (fun _ _ => mem_univ _)).comp (isPLOn_joinCoords _)
      (fun z hz => joinCoords_mem hc hz),
    ((isPLOn_appendLM univ).comp hjm' (fun _ _ => mem_univ _)).comp (isPLOn_joinCoords _)
      (fun z hz => joinCoords_mem hc hz),
    fun z hz => appendLM_mem (hjmm (joinCoords_mem hc hz)),
    fun z hz => appendLM_mem (hjmm' (joinCoords_mem hc hz)), ?_, ?_, ?_, ?_⟩
  · intro z hz
    simp only [Function.comp_apply]
    rw [joinCoords_appendLM (hjmm (joinCoords_mem hc hz)), hjinv (joinCoords_mem hc hz),
      appendLM_joinCoords]
  · intro z hz
    simp only [Function.comp_apply]
    rw [joinCoords_appendLM (hjmm' (joinCoords_mem hc hz)), hjinv' (joinCoords_mem hc hz),
      appendLM_joinCoords]
  · intro z hz
    obtain ⟨a', ha', b', hb', t, ht, hκ⟩ := joinCoords_mem hc (crossSphere_subset_crossBall hz)
    simp only [Function.comp_apply]
    rw [hκ]
    show appendLM n c (joinMap f id (joinPt a' b' t)) = z
    rw [joinMap_joinPt]
    have hfix' : joinPt (f a') (id b') t = joinPt a' b' t := by
      rcases eq_or_ne t 1 with rfl | ht1
      · simp [joinPt]
      · have hl : l1Norm z = (1 - t) * l1Norm a' + t := by
          have h1 : splitL n c z = (1 - t) • a' := congrArg Prod.fst hκ
          have h2 : splitR n c z = t • b' := congrArg (fun w => w.2.1) hκ
          rw [← append_split z, l1Norm_append, h1, h2, l1Norm_smul, l1Norm_smul,
            abs_of_nonneg (sub_nonneg.2 ht.2), abs_of_nonneg ht.1, mem_crossSphere.1 hb', mul_one]
        have h1t : (1 - t) ≠ 0 := sub_ne_zero.2 (Ne.symm ht1)
        have ha1 : l1Norm a' = 1 := by
          rw [mem_crossSphere.1 hz] at hl
          have : (1 - t) * l1Norm a' = (1 - t) * 1 := by linarith
          exact mul_left_cancel₀ h1t this
        rw [hfix a' ha1, id]
    rw [hfix', ← hκ, appendLM_joinCoords]
  · intro x hx
    simp only [Function.comp_apply, joinCoords, splitL_append, splitR_append, l1Norm_zero]
    simp [jm, joinMap, appendLM_apply]

end Join

/-! ### The model extension rel boundary -/

section ModelRel

variable {n c : ℕ}

theorem mem_coordSub_iff_splitR {z : Fin (n + c) → ℝ} :
    z ∈ coordSub (n + c) n ↔ splitR n c z = 0 := by
  constructor
  · intro hz; funext j
    exact hz (Fin.natAdd n j) (by simp)
  · intro hz i hi
    have : i = Fin.natAdd n ⟨i - n, by omega⟩ := Fin.ext (by simp; omega)
    rw [this]
    exact congrFun hz _

theorem append_zero_mem_coordSub (x : Fin n → ℝ) :
    (Fin.append x (0 : Fin c → ℝ)) ∈ coordSub (n + c) n := by
  rw [mem_coordSub_iff_splitR, splitR_append]

theorem append_splitL_of_mem {z : Fin (n + c) → ℝ} (hz : z ∈ coordSub (n + c) n) :
    Fin.append (splitL n c z) 0 = z := by
  conv_rhs => rw [← append_split z, mem_coordSub_iff_splitR.1 hz]

theorem l1Norm_append_zero (x : Fin n → ℝ) :
    l1Norm (Fin.append x (0 : Fin c → ℝ)) = l1Norm x := by
  rw [l1Norm_append, l1Norm_zero, add_zero]

theorem l1Norm_splitL_le (z : Fin (n + c) → ℝ) : l1Norm (splitL n c z) ≤ l1Norm z := by
  conv_rhs => rw [← append_split z]
  rw [l1Norm_append]
  linarith [l1Norm_nonneg (splitR n c z)]

/-- `x ↦ (x, 0)`, as a continuous linear map. -/
def appendZero (n c : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin (n + c) → ℝ) :=
  (LinearMap.toContinuousLinearMap (appendLM n c)).comp
    (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ((Fin c → ℝ) × ℝ))

theorem appendZero_apply (x : Fin n → ℝ) : appendZero n c x = Fin.append x 0 := by
  simp [appendZero, appendLM_apply]

/-- **The model extension rel boundary.** Let `β` be a PL self-homeomorphism of the model sphere
`crossSphere (n + c)` preserving the flat subsphere, and `γ` a PL self-homeomorphism of the flat
ball that agrees with `β` on the flat sphere. Then some PL self-homeomorphism of the model ball is
`β` on the sphere and `γ` on the flat ball. -/
theorem exists_model_rel {c' : ℕ} (hn : 0 < n)
    (β : PLEquiv (crossSphere (n + (c' + 1))) (crossSphere (n + (c' + 1))))
    (hβ : β.MapsPair (coordSub (n + (c' + 1)) n)
      (crossSphere (n + (c' + 1)) ∩ coordSub (n + (c' + 1)) n))
    {γ γ' : (Fin (n + (c' + 1)) → ℝ) → (Fin (n + (c' + 1)) → ℝ)}
    (hγ : TauCeti.IsPLOn γ (crossBall (n + (c' + 1)) ∩ coordSub (n + (c' + 1)) n))
    (hγ' : TauCeti.IsPLOn γ' (crossBall (n + (c' + 1)) ∩ coordSub (n + (c' + 1)) n))
    (hγm : MapsTo γ (crossBall (n + (c' + 1)) ∩ coordSub (n + (c' + 1)) n)
      (crossBall (n + (c' + 1)) ∩ coordSub (n + (c' + 1)) n))
    (hγ'm : MapsTo γ' (crossBall (n + (c' + 1)) ∩ coordSub (n + (c' + 1)) n)
      (crossBall (n + (c' + 1)) ∩ coordSub (n + (c' + 1)) n))
    (hγi : LeftInvOn γ' γ (crossBall (n + (c' + 1)) ∩ coordSub (n + (c' + 1)) n))
    (hγi' : LeftInvOn γ γ' (crossBall (n + (c' + 1)) ∩ coordSub (n + (c' + 1)) n))
    (hγβ : ∀ z (hz : z ∈ crossSphere (n + (c' + 1))), z ∈ coordSub (n + (c' + 1)) n →
      γ z = β.toHomeomorph ⟨z, hz⟩) :
    ∃ Φ Φ' : (Fin (n + (c' + 1)) → ℝ) → (Fin (n + (c' + 1)) → ℝ),
      TauCeti.IsPLOn Φ (crossBall (n + (c' + 1))) ∧ TauCeti.IsPLOn Φ' (crossBall (n + (c' + 1))) ∧
      MapsTo Φ (crossBall (n + (c' + 1))) (crossBall (n + (c' + 1))) ∧
      MapsTo Φ' (crossBall (n + (c' + 1))) (crossBall (n + (c' + 1))) ∧
      LeftInvOn Φ' Φ (crossBall (n + (c' + 1))) ∧ LeftInvOn Φ Φ' (crossBall (n + (c' + 1))) ∧
      (∀ z (hz : z ∈ crossSphere (n + (c' + 1))), Φ z = β.toHomeomorph ⟨z, hz⟩) ∧
      (∀ z ∈ crossBall (n + (c' + 1)) ∩ coordSub (n + (c' + 1)) n, Φ z = γ z) := by
  classical
  obtain ⟨C₀, hCpair, hCβ, -⟩ := exists_coneExtension_model (m := n + c') (k := n) hn
    (by omega) inter_subset_left β hβ (isConeInjective_zero_crossSphere _)
  set C := C₀.cast rfl (coneSet_zero_crossSphere (q := n + (c' + 1)) (by omega))
  have hCF : ∀ x : crossBall (n + (c' + 1)), (C.toHomeomorph x : Fin (n + (c' + 1)) → ℝ) ∈ (crossBall (n + (c' + 1)) ∩ coordSub (n + (c' + 1)) n) ↔ (x : Fin (n + (c' + 1)) → ℝ) ∈ coordSub (n + (c' + 1)) n := by
    intro x
    rw [PLEquiv.cast_apply, ← coneSet_zero_crossSphere_coordSub hn (by omega)]
    exact hCpair x
  have hCs : ∀ z (hz : z ∈ crossSphere (n + (c' + 1))),
      (C.toHomeomorph ⟨z, crossSphere_subset_crossBall hz⟩ : Fin (n + (c' + 1)) → ℝ) = β.toHomeomorph ⟨z, hz⟩ := by
    intro z hz
    rw [PLEquiv.cast_apply]
    exact hCβ z hz
  obtain ⟨fC, gC, hfC, hgC, hfCe, hgCe⟩ := C.exists_maps
  have hfCm : MapsTo fC (crossBall (n + (c' + 1))) (crossBall (n + (c' + 1))) := fun z hz => by
    rw [hfCe ⟨z, hz⟩]; exact Subtype.coe_prop _
  have hgCm : MapsTo gC (crossBall (n + (c' + 1))) (crossBall (n + (c' + 1))) := fun z hz => by
    rw [hgCe ⟨z, hz⟩]; exact Subtype.coe_prop _
  have hCi : LeftInvOn gC fC (crossBall (n + (c' + 1))) := fun z hz => by
    rw [hfCe ⟨z, hz⟩, hgCe (C.toHomeomorph ⟨z, hz⟩), Homeomorph.symm_apply_apply]
  have hCi' : LeftInvOn fC gC (crossBall (n + (c' + 1))) := fun z hz => by
    rw [hgCe ⟨z, hz⟩, hfCe (C.toHomeomorph.symm ⟨z, hz⟩), Homeomorph.apply_symm_apply]
  have hfCF : MapsTo fC (crossBall (n + (c' + 1)) ∩ coordSub (n + (c' + 1)) n) (crossBall (n + (c' + 1)) ∩ coordSub (n + (c' + 1)) n) := fun z hz => by
    rw [hfCe ⟨z, hz.1⟩]; exact (hCF ⟨z, hz.1⟩).2 hz.2
  have hgCF : MapsTo gC (crossBall (n + (c' + 1)) ∩ coordSub (n + (c' + 1)) n) (crossBall (n + (c' + 1)) ∩ coordSub (n + (c' + 1)) n) := fun z hz => by
    refine ⟨hgCm hz.1, ?_⟩
    have h1 := (hCF ⟨gC z, hgCm hz.1⟩)
    rw [← hfCe ⟨gC z, hgCm hz.1⟩] at h1
    simp only at h1
    rw [hCi' hz.1] at h1
    exact h1.1 hz
  have hfCs : ∀ z (hz : z ∈ crossSphere (n + (c' + 1))), fC z = β.toHomeomorph ⟨z, hz⟩ := fun z hz => by
    rw [hfCe ⟨z, crossSphere_subset_crossBall hz⟩]; exact hCs z hz
  -- `γ ∘ gC` is the identity on the flat sphere
  have hγgC : ∀ z ∈ crossSphere (n + (c' + 1)), z ∈ coordSub (n + (c' + 1)) n → γ (gC z) = z := by
    intro z hz hzF
    set w : crossSphere (n + (c' + 1)) := β.toHomeomorph.symm ⟨z, hz⟩
    have hβw : (β.toHomeomorph w : Fin (n + (c' + 1)) → ℝ) = z := by simp [w]
    have hgw : gC z = w := by
      have := hfCs w w.2
      rw [hβw] at this
      rw [← this, hCi (crossSphere_subset_crossBall w.2)]
    have hwF : (w : Fin (n + (c' + 1)) → ℝ) ∈ coordSub (n + (c' + 1)) n := (hβ w).1 (by rw [hβw]; exact ⟨hz, hzF⟩)
    rw [hgw, hγβ w w.2 hwF, hβw]
  -- the flat map `j` on `crossBall n`
  have happ : ∀ x ∈ crossBall n, appendZero n (c' + 1) x ∈ (crossBall (n + (c' + 1)) ∩ coordSub (n + (c' + 1)) n) := fun x hx => by
    rw [appendZero_apply]
    exact ⟨by rw [mem_crossBall, l1Norm_append_zero]; exact hx, append_zero_mem_coordSub x⟩
  set j : (Fin n → ℝ) → (Fin n → ℝ) := splitL n (c' + 1) ∘ γ ∘ gC ∘ appendZero n (c' + 1)
  set j' : (Fin n → ℝ) → (Fin n → ℝ) := splitL n (c' + 1) ∘ fC ∘ γ' ∘ appendZero n (c' + 1)
  have hsplitm : ∀ z ∈ crossBall (n + (c' + 1)), splitL n (c' + 1) z ∈ crossBall n := fun z hz =>
    (l1Norm_splitL_le z).trans hz
  have hrecon : ∀ z ∈ (crossBall (n + (c' + 1)) ∩ coordSub (n + (c' + 1)) n), appendZero n (c' + 1) (splitL n (c' + 1) z) = z := fun z hz => by
    rw [appendZero_apply]; exact append_splitL_of_mem hz.2
  have hj : TauCeti.IsPLOn j (crossBall n) :=
    (isPLOn_continuousAffineMap (splitL n (c' + 1)).toContinuousAffineMap univ).comp
      ((hγ.comp ((hgC.mono inter_subset_left).comp
        (isPLOn_continuousAffineMap (appendZero n (c' + 1)).toContinuousAffineMap _) happ)
        (fun x hx => hgCF (happ x hx))))
      (fun _ _ => mem_univ _)
  have hj' : TauCeti.IsPLOn j' (crossBall n) :=
    (isPLOn_continuousAffineMap (splitL n (c' + 1)).toContinuousAffineMap univ).comp
      (((hfC.mono inter_subset_left).comp (hγ'.comp
        (isPLOn_continuousAffineMap (appendZero n (c' + 1)).toContinuousAffineMap _) happ)
        (fun x hx => hγ'm (happ x hx))))
      (fun _ _ => mem_univ _)
  have hjm : MapsTo j (crossBall n) (crossBall n) := fun x hx =>
    hsplitm _ (hγm (hgCF (happ x hx))).1
  have hj'm : MapsTo j' (crossBall n) (crossBall n) := fun x hx =>
    hsplitm _ (hfCF (hγ'm (happ x hx))).1
  have hji : LeftInvOn j' j (crossBall n) := fun x hx => by
    simp only [j, j', Function.comp_apply]
    rw [hrecon _ (hγm (hgCF (happ x hx))), hγi (hgCF (happ x hx)), hCi' (happ x hx).1,
      appendZero_apply, splitL_append]
  have hji' : LeftInvOn j j' (crossBall n) := fun x hx => by
    simp only [j, j', Function.comp_apply]
    rw [hrecon _ (hfCF (hγ'm (happ x hx))), hCi (hγ'm (happ x hx)).1, hγi' (happ x hx),
      appendZero_apply, splitL_append]
  have hjfix : ∀ x ∈ crossSphere n, j x = x := fun x hx => by
    simp only [j, Function.comp_apply]
    rw [hγgC _ (by rw [appendZero_apply, mem_crossSphere, l1Norm_append_zero]; exact hx)
      (happ x (crossSphere_subset_crossBall hx)).2, appendZero_apply, splitL_append]
  obtain ⟨J, J', hJ, hJ', hJm, hJ'm, hJi, hJi', hJfix, hJflat⟩ :=
    exists_joinExtension (c := c' + 1) (Nat.succ_pos c') hj hj' hjm hj'm hji hji' hjfix
  refine ⟨J ∘ fC, gC ∘ J', hJ.comp hfC hfCm, hgC.comp hJ' hJ'm, hJm.comp hfCm, hgCm.comp hJ'm,
    fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · simp only [Function.comp_apply]; rw [hJi (hfCm hz), hCi hz]
  · simp only [Function.comp_apply]; rw [hCi' (hJ'm hz), hJi' hz]
  · simp only [Function.comp_apply]
    rw [hfCs z hz]
    exact hJfix _ (β.toHomeomorph ⟨z, hz⟩).2
  · simp only [Function.comp_apply]
    have hfz := hfCF hz
    rw [← append_splitL_of_mem hfz.2, hJflat _ (hsplitm _ hfz.1)]
    simp only [j, Function.comp_apply]
    rw [hrecon _ hfz, hCi hz.1, ← appendZero_apply, hrecon _ (hγm hz)]

end ModelRel

/-! ### Ball pairs -/

section Pairs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The maps of a standard ball pair. -/
theorem IsStdBallPair.exists_maps' {q n : ℕ} {B D : Set E} (h : IsStdBallPair q n B D) :
    ∃ f : (Fin q → ℝ) → E, ∃ fi : E → (Fin q → ℝ), TauCeti.IsPLOn f (crossBall q) ∧ TauCeti.IsPLOn fi B ∧
      MapsTo f (crossBall q) B ∧ MapsTo fi B (crossBall q) ∧
      LeftInvOn fi f (crossBall q) ∧ LeftInvOn f fi B ∧
      (∀ z ∈ crossBall q, f z ∈ D ↔ z ∈ coordSub q n) ∧
      (∀ z ∈ crossBall q, f z ∈ plBoundary q B ↔ z ∈ crossSphere q) := by
  obtain ⟨-, -, e, he⟩ := h
  obtain ⟨f, fi, hf, hfi, hfe, hfie⟩ := e.exists_maps
  refine ⟨f, fi, hf, hfi, fun z hz => by rw [hfe ⟨z, hz⟩]; exact Subtype.coe_prop _,
    fun y hy => by rw [hfie ⟨y, hy⟩]; exact Subtype.coe_prop _,
    fun z hz => by rw [hfe ⟨z, hz⟩, hfie (e.toHomeomorph ⟨z, hz⟩), Homeomorph.symm_apply_apply],
    fun y hy => by rw [hfie ⟨y, hy⟩, hfe (e.toHomeomorph.symm ⟨y, hy⟩), Homeomorph.apply_symm_apply],
    fun z hz => by rw [hfe ⟨z, hz⟩]; exact he ⟨z, hz⟩,
    fun z hz => by rw [hfe ⟨z, hz⟩]; exact e.mapsPair_crossSphere_plBoundary ⟨z, hz⟩⟩

/-- **Extension rel boundary for standard ball pairs.** Let `(B, D₁)` and `(B, D₂)` be standard
`(q, n)` ball pairs (`0 < n < q`), and `g` a PL homeomorphism `D₁ ≅ D₂` that is the identity on
`∂D₁`. Then some PL self-homeomorphism `H` of `B` is the identity on `∂B` and equals `g` on `D₁`. -/
theorem exists_relHomeo_of_isStdBallPair {q n : ℕ} (hn : 0 < n) (hnq : n < q) {B D₁ D₂ : Set E}
    (h₁ : IsStdBallPair q n B D₁) (h₂ : IsStdBallPair q n B D₂) {g g' : E → E}
    (hg : TauCeti.IsPLOn g D₁) (hg' : TauCeti.IsPLOn g' D₂) (hgm : MapsTo g D₁ D₂) (hg'm : MapsTo g' D₂ D₁)
    (hgi : LeftInvOn g' g D₁) (hgi' : LeftInvOn g g' D₂)
    (hgfix : ∀ y ∈ plBoundary n D₁, g y = y) :
    ∃ H H' : E → E, TauCeti.IsPLOn H B ∧ TauCeti.IsPLOn H' B ∧ MapsTo H B B ∧ MapsTo H' B B ∧
      LeftInvOn H' H B ∧ LeftInvOn H H' B ∧ (∀ y ∈ plBoundary q B, H y = y) ∧
      (∀ y ∈ D₁, H y = g y) := by
  classical
  obtain ⟨c', rfl⟩ : ∃ c', q = n + (c' + 1) := ⟨q - n - 1, by omega⟩
  have hp₁ := h₁.isProperBallPair
  have hp₂ := h₂.isProperBallPair
  -- the boundaries of `D₁` and `D₂` agree
  have hD₁ : IsPLBallE n D₁ := hp₁.1.2.1
  let gE : PLEquiv D₁ D₂ := PLEquiv.ofInverse g g' hg hg' hgm hg'm hgi hgi'
  have hbd : plBoundary n D₁ = plBoundary n D₂ := by
    ext y
    constructor
    · intro hy
      have hyD : y ∈ D₁ := plBoundary_subset _ _ hy
      have := (gE.image_plBoundary hD₁ ⟨y, hyD⟩).2 hy
      simpa [gE, PLEquiv.ofInverse, hgfix y hy] using this
    · intro hy
      have hyD : y ∈ D₂ := plBoundary_subset _ _ hy
      have hx : g (g' y) = y := hgi' hyD
      have h1 : (gE.toHomeomorph ⟨g' y, hg'm hyD⟩ : E) ∈ plBoundary n D₂ := by
        show g (g' y) ∈ _; rw [hx]; exact hy
      have h2 := (gE.image_plBoundary hD₁ ⟨g' y, hg'm hyD⟩).1 h1
      rw [← hx, hgfix _ h2]; exact h2
  have hbB : D₁ ∩ plBoundary (n + (c' + 1)) B = D₂ ∩ plBoundary (n + (c' + 1)) B := by
    rw [hp₁.2, hp₂.2, hbd]
  obtain ⟨f₁, f₁i, hf₁, hf₁i, hf₁m, hf₁im, hf₁l, hf₁r, hf₁D, hf₁S⟩ := h₁.exists_maps'
  obtain ⟨f₂, f₂i, hf₂, hf₂i, hf₂m, hf₂im, hf₂l, hf₂r, hf₂D, hf₂S⟩ := h₂.exists_maps'
  -- the boundary map `β = e₂⁻¹ e₁` on the model sphere
  have hS : crossSphere (n + (c' + 1)) ⊆ crossBall (n + (c' + 1)) := crossSphere_subset_crossBall
  have hβm : MapsTo (f₂i ∘ f₁) (crossSphere (n + (c' + 1))) (crossSphere (n + (c' + 1))) :=
    fun z hz => by
      have hb := (hf₁S z (hS hz)).2 hz
      have hy := hf₁m (hS hz)
      rw [Function.comp_apply, ← hf₂S _ (hf₂im hy), hf₂r hy]; exact hb
  have hβ'm : MapsTo (f₁i ∘ f₂) (crossSphere (n + (c' + 1))) (crossSphere (n + (c' + 1))) :=
    fun z hz => by
      have hb := (hf₂S z (hS hz)).2 hz
      have hy := hf₂m (hS hz)
      rw [Function.comp_apply, ← hf₁S _ (hf₁im hy), hf₁r hy]; exact hb
  let β : PLEquiv (crossSphere (n + (c' + 1))) (crossSphere (n + (c' + 1))) :=
    PLEquiv.ofInverse (f₂i ∘ f₁) (f₁i ∘ f₂)
      ((hf₂i.comp (hf₁.mono hS) (fun z hz => hf₁m (hS hz))))
      ((hf₁i.comp (hf₂.mono hS) (fun z hz => hf₂m (hS hz)))) hβm hβ'm
      (fun z hz => by simp only [Function.comp_apply]; rw [hf₂r (hf₁m (hS hz)), hf₁l (hS hz)])
      (fun z hz => by simp only [Function.comp_apply]; rw [hf₁r (hf₂m (hS hz)), hf₂l (hS hz)])
  have hβapp : ∀ z (hz : z ∈ crossSphere (n + (c' + 1))),
      (β.toHomeomorph ⟨z, hz⟩ : Fin (n + (c' + 1)) → ℝ) = f₂i (f₁ z) := fun _ _ => rfl
  have hβpair : β.MapsPair (coordSub (n + (c' + 1)) n)
      (crossSphere (n + (c' + 1)) ∩ coordSub (n + (c' + 1)) n) := by
    rintro ⟨z, hz⟩
    rw [hβapp]
    have hy := hf₁m (hS hz)
    have hyb := (hf₁S z (hS hz)).2 hz
    constructor
    · rintro ⟨-, hc⟩
      have : f₂ (f₂i (f₁ z)) ∈ D₂ := (hf₂D _ (hf₂im hy)).2 hc
      rw [hf₂r hy] at this
      have : f₁ z ∈ D₁ := (hbB.ge ⟨this, hyb⟩).1
      exact (hf₁D z (hS hz)).1 this
    · intro hc
      refine ⟨hβm hz, ?_⟩
      have h1 : f₁ z ∈ D₁ := (hf₁D z (hS hz)).2 hc
      have h2 : f₁ z ∈ D₂ := (hbB.le ⟨h1, hyb⟩).1
      rw [← hf₂D _ (hf₂im hy), hf₂r hy]; exact h2
  -- the flat map `γ = e₂⁻¹ g e₁`
  set Fl := crossBall (n + (c' + 1)) ∩ coordSub (n + (c' + 1)) n
  have hFl₁ : ∀ z ∈ Fl, f₁ z ∈ D₁ := fun z hz => (hf₁D z hz.1).2 hz.2
  have hFl₂ : ∀ y ∈ D₂, f₂i y ∈ Fl := fun y hy => by
    have hyB : y ∈ B := hp₂.1.2.2 hy
    refine ⟨hf₂im hyB, (hf₂D _ (hf₂im hyB)).1 ?_⟩
    rw [hf₂r hyB]; exact hy
  have hFl₂' : ∀ z ∈ Fl, f₂ z ∈ D₂ := fun z hz => (hf₂D z hz.1).2 hz.2
  have hFl₁' : ∀ y ∈ D₁, f₁i y ∈ Fl := fun y hy => by
    have hyB : y ∈ B := hp₁.1.2.2 hy
    refine ⟨hf₁im hyB, (hf₁D _ (hf₁im hyB)).1 ?_⟩
    rw [hf₁r hyB]; exact hy
  have hD₁B : D₁ ⊆ B := hp₁.1.2.2
  have hD₂B : D₂ ⊆ B := hp₂.1.2.2
  obtain ⟨Φ, Φ', hΦ, hΦ', hΦm, hΦ'm, hΦi, hΦi', hΦS, hΦF⟩ := exists_model_rel hn β hβpair
    (γ := f₂i ∘ g ∘ f₁) (γ' := f₁i ∘ g' ∘ f₂)
    ((hf₂i.mono hD₂B).comp (hg.comp (hf₁.mono inter_subset_left) hFl₁) (fun z hz => hgm (hFl₁ z hz)))
    ((hf₁i.mono hD₁B).comp (hg'.comp (hf₂.mono inter_subset_left) hFl₂')
      (fun z hz => hg'm (hFl₂' z hz)))
    (fun z hz => hFl₂ _ (hgm (hFl₁ z hz))) (fun z hz => hFl₁' _ (hg'm (hFl₂' z hz)))
    (fun z hz => by
      simp only [Function.comp_apply]
      rw [hf₂r (hD₂B (hgm (hFl₁ z hz))), hgi (hFl₁ z hz), hf₁l hz.1])
    (fun z hz => by
      simp only [Function.comp_apply]
      rw [hf₁r (hD₁B (hg'm (hFl₂' z hz))), hgi' (hFl₂' z hz), hf₂l hz.1])
    (fun z hz hzc => by
      simp only [Function.comp_apply]
      rw [hβapp]
      have hb : f₁ z ∈ plBoundary n D₁ := by
        rw [← hp₁.2]; exact ⟨hFl₁ z ⟨hS hz, hzc⟩, (hf₁S z (hS hz)).2 hz⟩
      rw [hgfix _ hb])
  refine ⟨f₂ ∘ Φ ∘ f₁i, f₁ ∘ Φ' ∘ f₂i, hf₂.comp (hΦ.comp hf₁i hf₁im) (fun y hy => hΦm (hf₁im hy)),
    hf₁.comp (hΦ'.comp hf₂i hf₂im) (fun y hy => hΦ'm (hf₂im hy)),
    fun y hy => hf₂m (hΦm (hf₁im hy)), fun y hy => hf₁m (hΦ'm (hf₂im hy)),
    fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · simp only [Function.comp_apply]
    rw [hf₂l (hΦm (hf₁im hy)), hΦi (hf₁im hy), hf₁r hy]
  · simp only [Function.comp_apply]
    rw [hf₁l (hΦ'm (hf₂im hy)), hΦi' (hf₂im hy), hf₂r hy]
  · have hyB : y ∈ B := plBoundary_subset _ _ hy
    have hz : f₁i y ∈ crossSphere (n + (c' + 1)) := by
      rw [← hf₁S _ (hf₁im hyB), hf₁r hyB]; exact hy
    simp only [Function.comp_apply]
    rw [hΦS _ hz, hβapp, hf₁r hyB, hf₂r hyB]
  · simp only [Function.comp_apply]
    rw [hΦF _ (hFl₁' y hy)]
    simp only [Function.comp_apply]
    rw [hf₁r (hD₁B hy), hf₂r (hD₂B (hgm hy))]

/-- **Extension by the identity.** A PL self-homeomorphism `H` of `B` that fixes `B ∩ C` pointwise
extends by the identity on `C` to a PL self-homeomorphism of `B ∪ C` (compact polyhedra). -/
theorem exists_extend_by_id [FiniteDimensional ℝ E] {B C : Set E} (hB : IsCompactPolyhedron B)
    (hC : IsCompactPolyhedron C) {H H' : E → E} (hH : TauCeti.IsPLOn H B) (hH' : TauCeti.IsPLOn H' B)
    (hHm : MapsTo H B B) (hH'm : MapsTo H' B B) (hinv : LeftInvOn H' H B)
    (hinv' : LeftInvOn H H' B) (hfix : ∀ y ∈ B ∩ C, H y = y) :
    ∃ G G' : E → E, TauCeti.IsPLOn G (B ∪ C) ∧ TauCeti.IsPLOn G' (B ∪ C) ∧ MapsTo G (B ∪ C) (B ∪ C) ∧
      MapsTo G' (B ∪ C) (B ∪ C) ∧ LeftInvOn G' G (B ∪ C) ∧ LeftInvOn G G' (B ∪ C) ∧
      (∀ y ∈ B, G y = H y) ∧ (∀ y ∉ B, G y = y) := by
  classical
  have hfix' : ∀ y ∈ B ∩ C, H' y = y := fun y hy => by
    have := hinv hy.1
    rwa [hfix y hy] at this
  refine ⟨B.piecewise H id, B.piecewise H' id, isPLOn_union hB hC
      (hH.congr fun y hy => by simp [hy]) ((isPLOn_id C).congr fun y hy => ?_),
    isPLOn_union hB hC (hH'.congr fun y hy => by simp [hy]) ((isPLOn_id C).congr fun y hy => ?_),
    fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_,
    fun y hy => by simp [hy], fun y hy => by simp [hy]⟩
  · by_cases hyB : y ∈ B
    · simp [hyB, hfix y ⟨hyB, hy⟩]
    · simp [hyB]
  · by_cases hyB : y ∈ B
    · simp [hyB, hfix' y ⟨hyB, hy⟩]
    · simp [hyB]
  · by_cases hyB : y ∈ B
    · simp only [Set.piecewise_eq_of_mem _ _ _ hyB]; exact Or.inl (hHm hyB)
    · simp only [Set.piecewise_eq_of_notMem _ _ _ hyB, id]; exact hy
  · by_cases hyB : y ∈ B
    · simp only [Set.piecewise_eq_of_mem _ _ _ hyB]; exact Or.inl (hH'm hyB)
    · simp only [Set.piecewise_eq_of_notMem _ _ _ hyB, id]; exact hy
  · by_cases hyB : y ∈ B
    · rw [Set.piecewise_eq_of_mem _ _ _ hyB, Set.piecewise_eq_of_mem _ _ _ (hHm hyB), hinv hyB]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hyB, id, Set.piecewise_eq_of_notMem _ _ _ hyB, id]
  · by_cases hyB : y ∈ B
    · rw [Set.piecewise_eq_of_mem _ _ _ hyB, Set.piecewise_eq_of_mem _ _ _ (hH'm hyB), hinv' hyB]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hyB, id, Set.piecewise_eq_of_notMem _ _ _ hyB, id]

end Pairs

end TopComb
