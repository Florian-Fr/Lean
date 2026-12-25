module

public import TopComb.TransformationGroups.HomotopySphereInvolutions.ProductStrip

/-!
# Levels in product ends

* `TopComb.FixedOrientation.positive_cons_of_product`: positive frames at a level of a product;
* `TopComb.SmoothInvolution.isLevel_of_product`: the levels in a product end are levels of the
  function in the sense of `TopComb.SmoothInvolution.IsLevel`;
* `TopComb.SmoothInvolution.CylEquivalent.lEquivalent`: cylinders with product ends give
  `L`-equivalences, and `TopComb.SmoothInvolution.LEquivalent.refl`, `symm`, `trans`: the relation
  of `L`-equivalence is an equivalence relation on compact manifolds.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module Function

open scoped Manifold ContDiff

namespace TopComb

variable {n k : ℕ}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W]
  {f : W → ℝ} {a : ℝ} {S : N × ℝ → W}

omit [IsManifold (𝓡 n) ∞ N] [IsManifold I ∞ W] in
/-- The differential of `f` in a product on which `f` is the second coordinate. -/
theorem mvfderiv_of_product {x : N} (hS : IsLocalDiffeomorphAt (modelQ n) I ∞ S (x, a))
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (S (x, a))) (hfS : ∀ᶠ p in 𝓝 (x, a), f (S p) = p.2)
    (v : Euc n × ℝ) : mvfderiv I f (S (x, a)) (mfderiv (modelQ n) I S (x, a) v) = v.2 := by
  have h1 := mfderiv_comp_apply (x, a) hf (hS.mdifferentiableAt (by simp)) v
  have h2 : f ∘ S =ᶠ[𝓝 (x, a)] Prod.snd := hfS
  rw [h2.mfderiv_eq, mfderiv_snd] at h1
  exact h1.symm

omit [IsManifold (𝓡 n) ∞ N] in
/-- **Positive frames at a level of a product.** Let `f` be the second coordinate of a product
`N × ℝ` near `(x, a)`. If the direction of the line, followed by horizontal vectors, is a positive
frame, then so is every fixed vector along which `f` increases, followed by these vectors. -/
theorem FixedOrientation.positive_cons_of_product {T : W → W} {m : ℕ}
    {o : FixedOrientation I T (m + 1)} {x : N}
    (hS : IsLocalDiffeomorphAt (modelQ n) I ∞ S (x, a))
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (S (x, a))) (hfS : ∀ᶠ p in 𝓝 (x, a), f (S p) = p.2)
    {b : Fin m → Euc n} (hb : o.Positive (S (x, a)) fun j =>
      mfderiv (modelQ n) I S (x, a) (consFrame (0, 1) b j)) {ν : TangentSpace I (S (x, a))}
    (hν : 0 < mvfderiv I f (S (x, a)) ν)
    (hν' : (mfderiv I I T (S (x, a)) ν : E) = ν) : o.Positive (S (x, a))
      (Fin.cons ν fun j => mfderiv (modelQ n) I S (x, a) ((b j, 0) : Euc n × ℝ)) := by
  obtain ⟨L, hL'⟩ : ∃ L : (Euc n × ℝ) ≃L[ℝ] E,
      ∀ v : Euc n × ℝ, (mfderiv (modelQ n) I S (x, a) v : E) = L v :=
    let ⟨L, hL⟩ := exists_continuousLinearEquiv_mfderiv hS
    ⟨L, fun v => (hL v).symm⟩
  set w : Euc n × ℝ := L.symm ν with hw
  have hLw : L w = ν := L.apply_symm_apply _
  have h1 : mvfderiv I f (S (x, a)) ν = w.2 := by
    rw [← mvfderiv_of_product hS hf hfS w]
    exact congrArg (fun u : E => (mvfderiv I f (S (x, a)) : E →L[ℝ] ℝ) u)
      (((hL' w).trans hLw).symm)
  rw [h1] at hν
  have h2 := (hb.isFixedFrame.2 ν).2 hν'
  have h3 : w ∈ Submodule.span ℝ (range (consFrame (0, 1) b)) := by
    have h4 : (ν : E) ∈ (Submodule.span ℝ (range (consFrame (0, 1) b))).map
        (L : Euc n × ℝ →ₗ[ℝ] E) := by
      rw [Submodule.map_span, ← range_comp]
      refine (congrArg (fun s : Set E => (ν : E) ∈ Submodule.span ℝ s)
        (congrArg range (funext fun j => ?_))).mp h2
      exact hL' _
    obtain ⟨u, hu, hu'⟩ := h4
    rwa [L.injective (hu'.trans hLw.symm)] at hu
  have h5 := (mem_span_consFrame (E := Euc n) one_ne_zero).1 h3
  have h6 : SameSide (E := Euc n × ℝ) (consFrame w b) (consFrame (0, 1) b) :=
    (sameSide_consFrame_iff (w := w.1) hν one_pos (by
      rw [smul_zero, sub_zero] at h5 ⊢
      exact h5)).2 (.refl b)
  refine (hb.iff_sameSide _).2 ?_
  have h7 := h6.map (L : Euc n × ℝ →ₗ[ℝ] E)
  refine (congrArg₂ (SameSide (E := E)) (funext fun j => ?_) (funext fun j => ?_)).mp h7
  · refine Fin.cases hLw (fun j => ?_) j
    exact (hL' _).symm
  · exact (hL' _).symm

namespace SmoothInvolution

variable {J : W → W} {o : FixedOrientation I (id : W → W) (n + 1)}
  {o' : FixedOrientation I J (k + 1)}

/-- **The levels in a product end.** Let `S : N × ℝ → W` be a local diffeomorphism at the points of
`N × {a}` such that `f` is the second coordinate there, and let the direction of the line, followed
by a positive frame of the object `A`, be a positive frame, for the manifolds and for the fixed
sets. If `S(·, a)` is an equivariant bijection of `N` onto the level `f⁻¹(a)`, then `A` is this
level. -/
theorem isLevel_of_product {A : SmoothInvolution n k N} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hS : ∀ x, IsLocalDiffeomorphAt (modelQ n) I ∞ S (x, a))
    (hfS : ∀ x, ∀ᶠ p in 𝓝 (x, a), f (S p) = p.2) (hinj : ∀ x y, S (x, a) = S (y, a) → x = y)
    (hr : ∀ w, f w = a → ∃ x, S (x, a) = w) (hJ : ∀ x, S (A x, a) = J (S (x, a)))
    (ho : ∀ x b, A.orientation.Positive x b → o.Positive (S (x, a)) fun j =>
      mfderiv (modelQ n) I S (x, a) (consFrame (0, 1) b j))
    (ho' : ∀ x b, A.fixedOrientation.Positive x b → o'.Positive (S (x, a)) fun j =>
      mfderiv (modelQ n) I S (x, a) (consFrame (0, 1) b j)) :
    A.IsLevel o o' f a fun x => S (x, a) := by
  have hd : ∀ x (v : Euc n), (mfderiv (𝓡 n) I (fun x => S (x, a)) x v : E) =
      mfderiv (modelQ n) I S (x, a) ((v, 0) : Euc n × ℝ) := fun x v => by
    refine (mfderiv_comp_apply x (g := S) (f := fun x => (x, a))
      ((hS x).mdifferentiableAt (by simp)) (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
      v).trans ?_
    rw [mfderiv_prod_left]
    rfl
  have hfr : ∀ x (ν : E) {m : ℕ} (b : Fin m → Euc n),
      (Fin.cons ν fun j => mfderiv (modelQ n) I S (x, a) ((b j, 0) : Euc n × ℝ) :
        Fin (m + 1) → E) = Fin.cons ν fun j => mfderiv (𝓡 n) I (fun x => S (x, a)) x (b j) :=
    fun x ν m b => congrArg (Fin.cons (α := fun _ => E) ν) (funext fun j => (hd x (b j)).symm)
  refine ⟨fun x => ?_, fun x y h => hinj x y h, fun x => ?_, ?_, hJ, fun x b hb ν hν => ?_,
    fun x b hb ν hν hν' => ?_⟩
  · exact (hS x).contMDiffAt.comp x (contMDiffAt_id.prodMk contMDiffAt_const)
  · obtain ⟨L, hL⟩ := exists_continuousLinearEquiv_mfderiv (hS x)
    intro v w h
    have h1 := (hd x v).symm.trans (Eq.trans h (hd x w))
    have h2 := L.injective (((hL _).trans h1).trans (hL _).symm)
    exact congrArg Prod.fst h2
  · refine Subset.antisymm ?_ fun w hw => hr w hw
    rintro _ ⟨x, rfl⟩
    exact (hfS x).self_of_nhds
  · exact hfr x ν b ▸ FixedOrientation.positive_cons_of_product (hS x)
      (hf.mdifferentiable (by simp) _) (hfS x) (ho x b hb) hν (by rw [mfderiv_id]; rfl)
  · exact hfr x ν b ▸ FixedOrientation.positive_cons_of_product (hS x)
      (hf.mdifferentiable (by simp) _) (hfS x) (ho' x b hb) hν hν'

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
  {P : Type*} [TopologicalSpace P] [ChartedSpace (Euc n) P] [IsManifold (𝓡 n) ∞ P]
  {A : SmoothInvolution n k M} {B : SmoothInvolution n k N}

omit [IsManifold (𝓡 n) ∞ N] [IsManifold (𝓡 n) ∞ M] in
/-- The differential of `h × id` on the frames of a product. -/
theorem mfderiv_prodMap_consFrame {h : N → M} {x : N} (hh : MDifferentiableAt (𝓡 n) (𝓡 n) h x)
    (t : ℝ) {m : ℕ} (b : Fin m → Euc n) :
    (fun j => (mfderiv (modelQ n) (modelQ n) (Prod.map h id) (x, t) (consFrame (0, 1) b j) :
      Euc n × ℝ)) = consFrame (0, 1) fun j => (mfderiv (𝓡 n) (𝓡 n) h x (b j) : Euc n) := by
  funext j
  refine (mfderiv_prodMap_id hh t _).trans ?_
  exact Fin.cases (Prod.ext (map_zero (mfderiv (𝓡 n) (𝓡 n) h x)) rfl) (fun j => rfl) j

/-- A level in a product end of a cylinder. -/
theorem Cylinder.isLevel {A' B' C' : SmoothInvolution n k M} (K : Cylinder A' B')
    {h : N ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M} (hA : B.IsEquivalence C' h)
    (hC : C'.orientation = A'.orientation) (hK : ∀ x, K (x, a) = (C' x, a))
    (hfo : ∀ x b, C'.fixedOrientation.Positive x b → K.fo.Positive (x, a) (consFrame (0, 1) b)) :
    B.IsLevel (A'.orientation.prodLine mdifferentiable_id :
      FixedOrientation (modelQ n) (id : M × ℝ → M × ℝ) (n + 1)) K.fo Prod.snd a
        fun x => (h x, a) := by
  have hh : IsLocalDiffeomorph (modelQ n) (modelQ n) ∞ (Prod.map h (id : ℝ → ℝ)) :=
    (h.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)).isLocalDiffeomorph
  refine isLevel_of_product (S := Prod.map h id) contMDiff_snd (fun x => hh _)
    (fun x => .of_forall fun _ => rfl) (fun x y hxy => h.injective (congrArg Prod.fst hxy))
    (fun w hw => ⟨h.symm w.1, Prod.ext (h.apply_symm_apply _) hw.symm⟩) (fun x => ?_)
    (fun x b hb => ?_) fun x b hb => ?_
  · exact (congrArg (fun y => (y, a)) (hA.apply_eq x)).trans (hK (h x)).symm
  · exact (congrArg ((A'.orientation.prodLine mdifferentiable_id).Positive (h x, a))
      (mfderiv_prodMap_consFrame (h.mdifferentiable (by simp) x) a b)).mpr
        ⟨_, hC ▸ hA.preserves x b hb, .refl _⟩
  · exact (congrArg (K.fo.Positive (h x, a))
      (mfderiv_prodMap_consFrame (h.mdifferentiable (by simp) x) a b)).mpr
        (hfo _ _ (hA.preserves_fixed x b hb))

/-- **A cylinder with product ends gives an `L`-equivalence.** -/
theorem CylEquivalent.lEquivalent [T2Space M] [CompactSpace M] (h : A.CylEquivalent B) :
    A.LEquivalent B := by
  obtain ⟨A', B', ⟨h₀, hA⟩, ⟨h₁, hB⟩, ⟨K⟩⟩ := h
  set a := min K.lo K.hi - 1 with ha
  set b := max K.lo K.hi + 1 with hb
  have ha' : a < K.lo := by linarith [min_le_left K.lo K.hi]
  have hb' : K.hi < b := by linarith [le_max_right K.lo K.hi]
  have hab : a < b := by linarith [min_le_left K.lo K.hi, le_max_left K.lo K.hi]
  have hh : IsLocalDiffeomorph (modelQ n) (modelQ n) ∞ (Prod.map h₀ (id : ℝ → ℝ)) :=
    (h₀.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)).isLocalDiffeomorph
  refine lEquivalent_of_product (Ψ := Prod.map h₀ id) contMDiff_snd K.contMDiff K.involutive hab
    (K.isLevel hA rfl (fun x => K.eq_lo x a ha'.le) (fun x => K.pos_lo x a ha'))
    (K.isLevel hB K.orientation_eq.symm (fun x => K.eq_hi x b hb'.le) (fun x => K.pos_hi x b hb'))
    hh (fun _ => rfl) (fun _ _ _ => rfl)
    (fun x x' _ _ h => h₀.injective (congrArg Prod.fst h))
    (fun w hw => ⟨h₀.symm w.1, w.2, hw, Prod.ext (h₀.apply_symm_apply _) rfl⟩) fun z hz => ?_
  refine ⟨not_lt.1 fun h => ?_, not_lt.1 fun h => ?_⟩
  · have h1 := congrArg Prod.snd ((K.involutive z).symm.trans
      (K.eq_lo (K z).1 (K z).2 (h.trans ha').le))
    exact h.not_ge (h1 ▸ hz.1)
  · have h1 := congrArg Prod.snd ((K.involutive z).symm.trans
      (K.eq_hi (K z).1 (K z).2 (hb'.trans h).le))
    exact h.not_ge (h1 ▸ hz.2)

theorem Equivalent.lEquivalent [T2Space M] [CompactSpace M] (h : A.Equivalent B) :
    A.LEquivalent B :=
  h.cylEquivalent.lEquivalent

theorem LEquivalent.refl [T2Space M] [CompactSpace M] (A : SmoothInvolution n k M) :
    A.LEquivalent A :=
  (Equivalent.refl A).lEquivalent

/-- **`L`-equivalence is symmetric.** -/
theorem LEquivalent.symm [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
    (h : A.LEquivalent B) : B.LEquivalent A :=
  h.cylEquivalent.symm.lEquivalent

/-- **`L`-equivalence is transitive.** -/
theorem LEquivalent.trans [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
    {C : SmoothInvolution n k P} (h : A.LEquivalent B) (h' : B.LEquivalent C) :
    A.LEquivalent C :=
  (h.cylEquivalent.trans h'.cylEquivalent).lEquivalent

end SmoothInvolution

end TopComb
