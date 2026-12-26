module

public import TopComb.InvolutionInvariant.NormalProducts
public import TopComb.InvolutionInvariant.InducedOrientations
public import TopComb.BaseBordism.IndexVanishing

@[expose] public section

/-!
# The class of a section near a zero

Let `S` be a section of a bundle with a class `Θ` of the total space, and `a` a zero of `S`. Near
`a` the pull-back of `Θ` along `S` is the pull-back of the restriction of `Θ` to the fibre over `a`,
along the section in a frame of this fibre
(`TopComb.InvolutionInvariant.exists_section_germ`). The three-fold products of classes of Euclidean
spaces are associative up to a factor that depends only on the classes
(`TopComb.InvolutionInvariant.exists_relCup_assoc`).
-/

noncomputable section

open Set Topology Filter Function TauCeti Module
open TopComb.FramedManifolds TopComb.BaseBordism

namespace TopComb.InvolutionInvariant

section Sections

variable {X K E F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {P : C(K, E →L[ℝ] E)} {O : Set X} {g : C(O, K)} {Q : X → E →L[ℝ] E} {S : X → E} {A : Set X}

/-- **The class of a section near a zero** `a`. Let `κ` be a frame of the fibre over `g(a)` and
`π` a map with `κ ∘ π = P_{g(a)}`. Near `a` the zeros of `f = π ∘ S` are those of `S`, and
`S^*Θ` is the class `f^*(κ^*Θ)`. -/
theorem exists_section_germ (H : IsTransverseZeroSet P O g Q S A)
    (hP : ∀ x, IsIdempotentElem (P x)) {a : X} (ha : a ∈ A) {κ : F →L[ℝ] E}
    (hκ : ∀ y, P (g ⟨a, H.subset ha⟩) (κ y) = κ y) (hi : Injective κ) {π : E →L[ℝ] F}
    (hπ : ∀ z, κ (π z) = P (g ⟨a, H.subset ha⟩) z) :
    ∃ (B : Set X) (hB : B ⊆ O) (f : C(B, F)), IsOpen B ∧ a ∈ B ∧ (∀ v : B, f v = π (S v)) ∧
      ∃ hf : MapsTo f {v : B | v.1 ∉ A} {0}ᶜ, ∀ (n : ℕ) (Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} n),
        pairPull (inclusionMap hB) (mapsTo_inclusionMap A hB) n
            (pairPull H.toTot H.mapsTo_toTot n Θ) =
          pairPull f hf n (pairPull (fibreMap _ κ hκ) (mapsTo_fibreMap hκ hi) n Θ) := by
  let a' : O := ⟨a, H.subset ha⟩
  have hg : ContinuousAt (fun v : O ↦ P (g v)) a' := (P.continuous.comp g.continuous).continuousAt
  obtain ⟨N, hN, hNa⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (mem_nhds_subtype_iff_nhdsWithin.1 (hg (Metric.ball_mem_nhds _ (one_half_pos (α := ℝ)))))
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 (inter_mem hN (H.isOpen.mem_nhds a'.2))
  let B := Metric.ball a ε
  have haB : a ∈ B := Metric.mem_ball_self hε
  have hB : B ⊆ O := fun v hv ↦ (hεN hv).2
  have hd (v : B) : dist (P (g (inclusionMap hB v))) (P (g a')) < 1 / 2 := by
    obtain ⟨w, hw, hwv⟩ := hNa ⟨(hεN v.2).1, hB v.2⟩
    rwa [show inclusionMap hB v = w from Subtype.ext hwv.symm]
  -- the segments to `a`
  have hγ (t : unitInterval) (v : B) : (1 - (t : ℝ)) • v.1 + (t : ℝ) • a ∈ B :=
    convex_ball a ε v.2 haB (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)
  let γ : C(unitInterval × B, B) := ⟨fun z ↦ ⟨_, hγ z.1 z.2⟩, by fun_prop⟩
  let s : C(B, E) := ⟨fun v ↦ S v, H.continuous_section.comp (inclusionMap hB).continuous⟩
  have hs (v : B) : P (g (inclusionMap hB v)) (s v) = s v := H.apply_section (inclusionMap hB v)
  have hs₀ (v : B) (hv : v.1 ∉ A) : s v ≠ 0 := fun h ↦ hv ((H.mem_iff v).2 ⟨hB v.2, h⟩)
  have hne (u v : B) (hv : v.1 ∉ A) : P (g (inclusionMap hB u)) (s v) ≠ 0 := fun h ↦
    hs₀ v hv (eq_zero_of_dist_lt_one ((dist_triangle_right _ _ _).trans_lt
      ((add_lt_add (hd u) (hd v)).trans_eq (add_halves 1))) (hs v) h)
  have hid (x : K) (z : E) : P x (P x z) = P x z := congrArg (fun L : E →L[ℝ] E ↦ L z) (hP x)
  let f : C(B, F) := ⟨fun v ↦ π (s v), by fun_prop⟩
  have hf : MapsTo f {v : B | v.1 ∉ A} {0}ᶜ := fun v hv h ↦ hne ⟨a, haB⟩ v hv (by
    refine (hπ (s v)).symm.trans ((congrArg κ h).trans (map_zero κ)))
  refine ⟨B, hB, f, Metric.isOpen_ball, haB, fun _ ↦ rfl, hf, fun n Θ ↦ ?_⟩
  let J : ContinuousMap.Homotopy (H.toTot.comp (inclusionMap hB)) ((fibreMap _ κ hκ).comp f) :=
    { toFun := fun z ↦ .of (g (inclusionMap hB (γ z))) (P (g (inclusionMap hB (γ z))) (s z.2))
        (hid _ _)
      continuous_toFun := Tot.continuous_iff.2
        ⟨g.continuous.comp ((inclusionMap hB).continuous.comp γ.continuous), (P.continuous.comp
          (g.continuous.comp ((inclusionMap hB).continuous.comp γ.continuous))).clm_apply
          (s.continuous.comp continuous_snd)⟩
      map_zero_left := fun v ↦ by
        have h : γ (0, v) = v := Subtype.ext (by simp [γ])
        refine Tot.ext (congrArg (fun u ↦ g (inclusionMap hB u)) h) ?_
        change P (g (inclusionMap hB (γ (0, v)))) (s v) = S v
        rw [h]
        exact hs v
      map_one_left := fun v ↦ by
        have h : γ (1, v) = ⟨a, haB⟩ := Subtype.ext (by simp [γ])
        refine Tot.ext (congrArg (fun u ↦ g (inclusionMap hB u)) h) ?_
        change P (g (inclusionMap hB (γ (1, v)))) (s v) = κ (π (s v))
        rw [h, hπ]
        rfl }
  rw [pairPull_pairPull, pairPull_pairPull]
  exact LinearMap.congr_fun (pairPull_eq_of_homotopy _ _ J (fun t v hv ↦ hne _ v hv) n) Θ

end Sections

section Associativity

variable {G₁ G₂ G₃ : Type} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [FiniteDimensional ℝ G₁]
  [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] [FiniteDimensional ℝ G₂] [NormedAddCommGroup G₃]
  [NormedSpace ℝ G₃] [FiniteDimensional ℝ G₃] {p q s u v n : ℕ}

/-- **The product class** `a × b` of `(G × F, G × F ∖ 0)`. -/
abbrev timesClass {G F : Type} [TopologicalSpace G] [T1Space G] [Zero G] [TopologicalSpace F]
    [T1Space F] [Zero F] {p q n : ℕ} (h : p + q = n) (a : PairH ℝ G {0}ᶜ p)
    (b : PairH ℝ F {0}ᶜ q) : PairH ℝ (G × F) {0}ᶜ n :=
  relCup ContinuousMap.fst ContinuousMap.snd isOpen_compl_singleton isOpen_compl_singleton
    (forall_mem_compl_zero 0) h a b

theorem timesClass_ne_zero (h₁ : finrank ℝ G₁ = p) (h₂ : finrank ℝ G₂ = q) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (h : p + q = n) {a : PairH ℝ G₁ {0}ᶜ p} (ha : a ≠ 0) {b : PairH ℝ G₂ {0}ᶜ q} (hb : b ≠ 0) :
    timesClass h a b ≠ 0 := by
  subst h₁ h₂
  exact relCup_fst_snd_ne_zero hp hq ha hb h

omit [NormedSpace ℝ G₁] [FiniteDimensional ℝ G₁] [NormedSpace ℝ G₂] [FiniteDimensional ℝ G₂]
  [NormedSpace ℝ G₃] [FiniteDimensional ℝ G₃] in
theorem forall_mem_compl_zero_triple (z : (G₁ × G₂) × G₃) (hz : z ∈ ({0}ᶜ : Set _)) :
    z.1.1 ∈ ({0}ᶜ : Set G₁) ∨ (z.1.2, z.2) ∈ ({0}ᶜ : Set (G₂ × G₃)) := by
  by_contra! h
  have h₁ : z.1.1 = 0 := not_not.1 h.1
  have h₂ : (z.1.2, z.2) = ((0, 0) : G₂ × G₃) := not_not.1 h.2
  exact hz (Prod.ext (Prod.ext h₁ (Prod.ext_iff.1 h₂).1) (Prod.ext_iff.1 h₂).2)

/-- The product of `a` and `w` as a class of `(G₁ × G₂) × G₃`. -/
def tripleClass (hn : p + u = n) (a : PairH ℝ G₁ {0}ᶜ p) (w : PairH ℝ (G₂ × G₃) {0}ᶜ u) :
    PairH ℝ ((G₁ × G₂) × G₃) {0}ᶜ n :=
  relCup ⟨fun z ↦ z.1.1, by fun_prop⟩ ⟨fun z ↦ (z.1.2, z.2), by fun_prop⟩ isOpen_compl_singleton
    isOpen_compl_singleton forall_mem_compl_zero_triple hn a w

theorem tripleClass_ne_zero (h₁ : finrank ℝ G₁ = p) (h₂ : finrank ℝ (G₂ × G₃) = u) (hp : 2 ≤ p)
    (hu : 2 ≤ u) (hn : p + u = n) {a : PairH ℝ G₁ {0}ᶜ p} (ha : a ≠ 0)
    {w : PairH ℝ (G₂ × G₃) {0}ᶜ u} (hw : w ≠ 0) : tripleClass hn a w ≠ 0 := fun h ↦ by
  let e : C(G₁ × (G₂ × G₃), (G₁ × G₂) × G₃) := ⟨fun z ↦ ((z.1, z.2.1), z.2.2), by fun_prop⟩
  have he : MapsTo e {0}ᶜ {0}ᶜ := fun z hz h ↦ by
    have h₁ : z.1 = 0 := congrArg (fun w ↦ w.1.1) h
    have h₂ : z.2.1 = 0 := congrArg (fun w ↦ w.1.2) h
    have h₃ : z.2.2 = 0 := congrArg Prod.snd h
    exact hz (Prod.ext h₁ (Prod.ext h₂ h₃))
  have h₃ := (congrArg (pairPull e he n) h).trans (map_zero _)
  rw [tripleClass, pairPull_relCup] at h₃
  exact timesClass_ne_zero h₁ h₂ hp hu hn ha hw h₃

/-- The two three-fold product classes agree up to a factor. -/
theorem exists_tripleClass_eq (h₁ : finrank ℝ G₁ = p) (h₂ : finrank ℝ G₂ = q)
    (h₃ : finrank ℝ G₃ = s) (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 2 ≤ s) (hu : q + s = u) (hv : p + q = v)
    (hn : p + u = n) (hn' : v + s = n) {a : PairH ℝ G₁ {0}ᶜ p} (ha : a ≠ 0)
    {b : PairH ℝ G₂ {0}ᶜ q} (hb : b ≠ 0) {c : PairH ℝ G₃ {0}ᶜ s} (hc : c ≠ 0) :
    ∃ ε : ℝ, ε ≠ 0 ∧ tripleClass hn a (timesClass hu b c) =
      ε • timesClass hn' (timesClass hv a b) c := by
  have h₁₂ : finrank ℝ (G₁ × G₂) = v := by rw [finrank_prod, h₁, h₂, hv]
  have h₂₃ : finrank ℝ (G₂ × G₃) = u := by rw [finrank_prod, h₂, h₃, hu]
  have hP := tripleClass_ne_zero h₁ h₂₃ hp (by omega) hn ha
    (timesClass_ne_zero h₂ h₃ hq hs hu hb hc)
  have hR : timesClass hn' (timesClass hv a b) c ≠ 0 := timesClass_ne_zero h₁₂ h₃ (by omega) hs hn'
    (timesClass_ne_zero h₁ h₂ hp hq hv ha hb) hc
  have hd : finrank ℝ ((G₁ × G₂) × G₃) = n := by rw [finrank_prod, h₁₂, h₃, hn']
  obtain ⟨ε, hε⟩ := exists_eq_smul_of_ne_zero ((G₁ × G₂) × G₃) hd hR
    (tripleClass hn a (timesClass hu b c))
  exact ⟨ε, fun h ↦ hP (by rw [hε, h, zero_smul]), hε⟩

/-- **Three-fold products**: `f₁^*a ⌣ (f₂, f₃)^*(b × c) = ε (f₁, f₂)^*(a × b) ⌣ f₃^*c`, with a
factor `ε ≠ 0` that is the same for all maps. -/
theorem exists_relCup_assoc (h₁ : finrank ℝ G₁ = p) (h₂ : finrank ℝ G₂ = q) (h₃ : finrank ℝ G₃ = s)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 2 ≤ s) (hu : q + s = u) (hv : p + q = v) (hn : p + u = n)
    (hn' : v + s = n) {a : PairH ℝ G₁ {0}ᶜ p} (ha : a ≠ 0) {b : PairH ℝ G₂ {0}ᶜ q} (hb : b ≠ 0)
    {c : PairH ℝ G₃ {0}ᶜ s} (hc : c ≠ 0) :
    ∃ ε : ℝ, ε ≠ 0 ∧ ∀ {X : Type} [TopologicalSpace X] {Z : Set X} (f₁ : C(X, G₁)) (f₂ : C(X, G₂))
      (f₃ : C(X, G₃)) (hZ : ∀ x ∈ Z, f₁ x ∈ ({0}ᶜ : Set G₁) ∨ f₂.prodMk f₃ x ∈ ({0}ᶜ : Set _))
      (hZ' : ∀ x ∈ Z, f₁.prodMk f₂ x ∈ ({0}ᶜ : Set (G₁ × G₂)) ∨ f₃ x ∈ ({0}ᶜ : Set G₃)),
      relCup f₁ (f₂.prodMk f₃) isOpen_compl_singleton isOpen_compl_singleton hZ hn a
          (timesClass hu b c) =
        ε • relCup (f₁.prodMk f₂) f₃ isOpen_compl_singleton isOpen_compl_singleton hZ' hn'
          (timesClass hv a b) c := by
  obtain ⟨ε, hε₀, hε⟩ := exists_tripleClass_eq h₁ h₂ h₃ hp hq hs hu hv hn hn' ha hb hc
  refine ⟨ε, hε₀, fun {X _ Z} f₁ f₂ f₃ hZ hZ' ↦ ?_⟩
  let F : C(X, (G₁ × G₂) × G₃) := (f₁.prodMk f₂).prodMk f₃
  have hF : MapsTo F Z {0}ᶜ := fun x hx h ↦ by
    rcases hZ' x hx with h₄ | h₄
    · exact h₄ (congrArg Prod.fst h)
    · exact h₄ (congrArg Prod.snd h)
  have h₅ := congrArg (pairPull F hF n) hε
  rw [map_smul, tripleClass, pairPull_relCup] at h₅
  exact h₅.trans (congrArg (ε • ·) (pairPull_relCup _ _ _ _ _ F hF c))

end Associativity

end TopComb.InvolutionInvariant
