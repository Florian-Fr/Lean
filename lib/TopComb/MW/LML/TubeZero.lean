module

public import TopComb.MW.LML.ZeroSphere
public import TopComb.MW.LML.TubeEndpointChart
public import TopComb.MW.LML.SliceChart
public import TopComb.Unknot.GaugeChart
public import TopComb.Unknot.CollarPush
public import TopComb.Unknot.ExpansionTools

@[expose] public section

/-!
# The unstabilized parametrized tube for surgery on a zero-sphere

The two endpoints have independent full-dimensional charts. Shrink both charts
uniformly to avoid the obstacle, each other, and the parts of the two given arcs
outside their linear terminal germs. Injectivity in each chart then recovers the
exact terminal interval. This constructs the tube from the LML hypotheses without
a block-bundle cancellation theorem in surgery dimension zero.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Filter Topology TauCeti

open ZeroSphere

variable {d ni nr : ℕ} {D : SurgeryData d ni nr 0}
variable {A : (Fin 1 → ℝ) × ℝ → Fin nr → ℝ}

/-- Both closed radius-three endpoint charts fit inside any specified open
neighborhoods of the corresponding endpoints. -/
theorem exists_extendedTube_zero_in (D : SurgeryData d ni nr 0)
    (hA : IsPiecewiseAffineOn A (CubeBd 1 ×ˢ Icc 0 1)) (hi : InjOn A (CubeBd 1 ×ˢ Icc 0 1))
    (hu : ∀ x ∈ CubeBd 1, A (x,1) = D.u x)
    (hm : MapsTo A (CubeBd 1 ×ˢ Icc 0 1) (D.M ∩ ball 0 1)) (hd : 3 ≤ ni+nr-d) :
    ∀ (W : (Fin 1 → ℝ) → Set (Fin nr → ℝ)),
      (∀ x ∈ CubeBd 1, IsOpen (W x)) → (∀ x ∈ CubeBd 1, A (x,1) ∈ W x) →
      ∃ T : ExtendedTube D A, ∀ x ∈ CubeBd 1, ∀ y ∈ closedBall 0 3, T.tube (x,y) ∈ W x := by
  intro W hWo hWz
  classical
  let Q := Fin D.q' → ℝ
  let f (b : Bool) (t : ℝ) := A (pole b,t)
  let z (b : Bool) := f b 1
  have h1 : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hmap (b : Bool) : MapsTo (fun t : ℝ => (pole b,t)) (Icc 0 1) (CubeBd 1 ×ˢ Icc 0 1) :=
    fun _ h => ⟨pole_mem b,h⟩
  have hpl (b : Bool) : IsPiecewiseAffineOn (f b) (Icc 0 1) :=
    hA.comp ((isPiecewiseAffineOn_vconst (pole b) _).prodMk
      (isPiecewiseAffineOn_continuousAffineMap (ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap _))
      (hmap b)
  have hinj (b : Bool) : InjOn (f b) (Icc 0 1) :=
    fun _ hx _ hy h => congrArg Prod.snd (hi (hmap b hx) (hmap b hy) h)
  have hm' (b : Bool) := hm.comp (hmap b)
  have hδ (b : Bool) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ G : Q → Fin nr → ℝ,
      IsPiecewiseAffineOn G (closedBall 0 δ) ∧ InjOn G (closedBall 0 δ) ∧
      MapsTo G (closedBall 0 δ) D.M ∧ ∀ t ∈ Icc 0 δ, G (t • (fun _ => (1:ℝ))) = f b (1-t) := by
    have h := exists_endpointChart (hpl b) (hinj b) ((hm' b).mono_right inter_subset_left)
      (D.isPLInteriorPoint_of_mem_openSlice (hm' b h1))
    simpa [Q,SurgeryData.q'] using h
  choose δ hδp hδle G hGpl hGi hGm hgray using hδ
  have hG0 (b : Bool) : G b 0 = z b := by
    simpa [z] using hgray b 0 ⟨le_rfl,(hδp b).le⟩
  let O (b : Bool) := (f (!b) '' Icc 0 1) ∪ (f b '' Icc 0 (1-δ b))
  have hOc (b : Bool) : IsCompact (O b) := (isCompact_Icc.image_of_continuousOn
    (hpl (!b)).continuousOn).union (isCompact_Icc.image_of_continuousOn
      ((hpl b).continuousOn.mono (Icc_subset_Icc_right (by linarith [hδp b]))))
  have hOo (b : Bool) : z b ∉ O b := by
    rintro (⟨t,ht,h⟩ | ⟨t,ht,h⟩)
    · have he := hi (hmap (!b) ht) (hmap b h1) h
      have hb : (!b) = b := pole_inj (congrArg Prod.fst he)
      cases b <;> contradiction
    · have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1, by linarith [ht.2,hδp b]⟩
      have he := hinj b ht' h1 h
      linarith [ht.2,hδp b]
  have hz_ne : z false ≠ z true := by
    intro h
    have he := hi (hmap false h1) (hmap true h1) h
    exact Bool.false_ne_true (pole_inj (congrArg Prod.fst he))
  let R := dist (z false) (z true)/3
  have hR : 0 < R := div_pos (dist_pos.mpr hz_ne) (by norm_num)
  have hsep : Disjoint (ball (z false) R) (ball (z true) R) :=
    ball_disjoint_ball (by dsimp [R]; linarith [dist_nonneg (x:=z false) (y:=z true)])
  let X := (fun x : Fin nr → ℝ => (x,(0:Fin (d-nr) → ℝ))) ⁻¹' D.Ξ
  have hX : IsClosed X := D.Ξ_cpt.isClosed.preimage (continuous_id.prodMk continuous_const)
  let V (b : Bool) := ball (z b) R ∩ ((O b)ᶜ ∩ (Xᶜ ∩ ball 0 1))
  have hVopen (b : Bool) : IsOpen (V b) :=
    isOpen_ball.inter ((hOc b).isClosed.isOpen_compl.inter (hX.isOpen_compl.inter isOpen_ball))
  have hVz (b : Bool) : z b ∈ V b := by
    refine ⟨mem_ball_self hR,hOo b,?_,(hm' b h1).2⟩
    change (A (pole b,1),0) ∉ D.Ξ
    rw [hu _ (pole_mem b)]
    exact disjoint_left.mp D.u_Ξ ⟨_,pole_mem b,rfl⟩
  have hrad (b : Bool) : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ δ b ∧ MapsTo (G b) (closedBall 0 ρ) (V b ∩ W (pole b)) := by
    have hnear := (hGpl b).continuousOn 0 (mem_closedBall_self (hδp b).le)
      (((hVopen b).inter (hWo _ (pole_mem b))).mem_nhds
        (hG0 b ▸ ⟨hVz b,hWz _ (pole_mem b)⟩))
    obtain ⟨r,hr,hrg⟩ := Metric.mem_nhdsWithin_iff.mp hnear
    let ρ := min (r/2) (δ b)
    have hr' : ρ < r := (min_le_left _ _).trans_lt (by linarith)
    exact ⟨ρ,lt_min (by linarith) (hδp b),min_le_right _ _,fun _ h =>
      hrg ⟨closedBall_subset_ball hr' h,closedBall_subset_closedBall (min_le_right _ _) h⟩⟩
  choose ρ hρ hρδ hρV using hrad
  let ε := min (ρ false) (ρ true) / 4
  have hε : 0 < ε := div_pos (lt_min (hρ _) (hρ _)) (by norm_num)
  have hfour (b : Bool) : 4*ε ≤ ρ b := by
    change 4*(min (ρ false) (ρ true)/4) ≤ ρ b
    rw [show 4 * (min (ρ false) (ρ true) / 4) = min (ρ false) (ρ true) by ring]
    cases b
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hεle : ε ≤ 1/4 := by linarith [hfour false,hρδ false,hδle false]
  let wide := CubeBd 1 ×ˢ (closedBall 0 3 : Set Q)
  have hsub : tubeDomain 0 D.q' ⊆ wide := Set.prod_mono_right (closedBall_subset_closedBall (by norm_num))
  have hscale (b : Bool) : MapsTo (fun y : Q => ε • y) (closedBall 0 3) (closedBall 0 (ρ b)) := by
    intro y hy
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos hε]
    linarith [mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) hε.le,hfour b]
  let T (p : (Fin 1 → ℝ) × Q) := G (side p.1) (ε • p.2)
  have hTV (p : (Fin 1 → ℝ) × Q) (hp : p ∈ wide) : T p ∈ V (side p.1) :=
    (hρV _ (hscale _ hp.2)).1
  have hTW (x : Fin 1 → ℝ) (hx : x ∈ CubeBd 1) (y : Q) (hy : y ∈ closedBall 0 3) :
      T (x,y) ∈ W x := by
    have h := (hρV (side x) (hscale _ hy)).2
    rw [pole_side hx] at h
    exact h
  have hwidepl : IsPiecewiseAffineOn T wide := by
    let S (b : Bool) : Set ((Fin 1 → ℝ) × Q) := {pole b} ×ˢ closedBall 0 3
    have hSP (b : Bool) : IsCompactPolyhedron (S b) := by
      apply UKCollar.isCompactPolyhedron_prod _ (isCell_closedBall_zero 3).isCompactPolyhedron
      simpa using isCompactPolyhedron_convexHull_finset ({pole b} : Finset (Fin 1 → ℝ))
    have hs : wide = S false ∪ S true := by
      ext ⟨x,y⟩
      constructor
      · rintro ⟨hx,hy⟩
        have he := pole_side hx
        cases h : side x
        · exact Or.inl ⟨show x = pole false by simpa [h] using he.symm,hy⟩
        · exact Or.inr ⟨show x = pole true by simpa [h] using he.symm,hy⟩
      · rintro (⟨hx,hy⟩ | ⟨hx,hy⟩)
        · exact ⟨(show x = pole false from hx) ▸ pole_mem false,hy⟩
        · exact ⟨(show x = pole true from hx) ▸ pole_mem true,hy⟩
    have hpl' (b : Bool) : TauCeti.IsPLOn T (S b) := by
      let L := ε • ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) Q
      have hp := isPiecewiseAffineOn_continuousAffineMap L.toContinuousAffineMap (S b)
      refine ((hGpl b).comp hp (fun p h => closedBall_subset_closedBall (hρδ b) (hscale b h.2))).isPLOn.congr ?_
      rintro ⟨x,y⟩ ⟨hx,hy⟩
      change G (side x) (ε • y) = G b (ε • y)
      rw [show x = pole b from hx,side_pole]
    rw [hs]
    exact (isPLOn_union (hSP false) (hSP true) (hpl' false) (hpl' true)).isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
      ((hSP false).isCompact.union (hSP true).isCompact)
  have hwidei : InjOn T wide := by
    rintro ⟨x,y⟩ hp ⟨x',y'⟩ hq he
    have hs : side x = side x' := by
      by_contra hne
      have hd' (b c : Bool) (h : b ≠ c) : Disjoint (ball (z b) R) (ball (z c) R) := by
        cases b <;> cases c <;> first | exact (h rfl).elim | exact hsep | exact hsep.symm
      have h := (hTV (x,y) hp).1
      have h' := (hTV (x',y') hq).1
      rw [← he] at h'
      exact disjoint_left.mp (hd' _ _ hne) h h'
    have hxy : x = x' := (pole_side hp.1).symm.trans ((congrArg pole hs).trans (pole_side hq.1))
    subst x'
    exact Prod.ext rfl (smul_right_injective Q hε.ne' (hGi _ (closedBall_subset_closedBall (hρδ _) (hscale _ hp.2))
      (closedBall_subset_closedBall (hρδ _) (hscale _ hq.2)) he))
  have hwm : MapsTo T wide (D.M ∩ ball 0 1) := fun p hp =>
    ⟨hGm _ (closedBall_subset_closedBall (hρδ _) (hscale _ hp.2)), (hTV p hp).2.2.2⟩
  have hwo (p : (Fin 1 → ℝ) × Q) (hp : p ∈ wide) : (T p,(0:Fin (d-nr) → ℝ)) ∉ D.Ξ := (hTV p hp).2.2.1
  have hray (x : CubeBd 1) (t : ℝ) (ht : t ∈ Icc 0 2) :
      T (x,t • (fun _ => (1:ℝ))) = A (x,1-ε*t) := by
    have hδε := hρδ (side x)
    have he : ε*t ∈ Icc 0 (δ (side x)) :=
      ⟨mul_nonneg hε.le ht.1, by nlinarith [hfour (side x),mul_le_mul_of_nonneg_left ht.2 hε.le]⟩
    change G (side x) (ε • t • (fun _ => (1:ℝ))) = _
    rw [smul_smul, hgray _ _ he]
    change A (pole (side x),_) = _
    rw [pole_side x.property]
  refine ⟨{
    tube := T
    ε := ε
    ε_pos := hε
    ε_le := hεle
    pl := hwidepl.mono hsub
    inj := hwidei.mono hsub
    mapsTo := hwm.mono_left hsub
    off := fun p hp => hwo p (hsub hp)
    ray := hray
    terminal := ?_
    pl_three := hwidepl
    inj_three := hwidei
    mapsTo_three := hwm
    off_three := hwo },hTW⟩
  apply Subset.antisymm
  · rintro _ ⟨⟨⟨x,y⟩,hp,he⟩,⟨⟨x',s⟩,⟨hx',hs⟩,rfl⟩⟩
    let b := side x
    have havoid := (hTV (x,y) (hsub hp)).2.1
    have havoid' : f (side x') s ∉ O b := by
      change A (pole (side x'),s) ∉ O b
      rw [pole_side hx', ← he]
      exact havoid
    have hsid : side x' = b := by
      by_contra h
      have flip : ∀ i j : Bool, i ≠ j → i = !j := by decide
      have h' : side x' = !b := flip _ _ h
      exact havoid' (Or.inl ⟨s,hs,by rw [h']⟩)
    have hsδ : 1-δ b ≤ s := by
      by_contra! h
      exact havoid' (Or.inr ⟨s,⟨hs.1,h.le⟩,by rw [hsid]⟩)
    have hv : (1-s) ∈ Icc 0 (δ b) := ⟨by linarith [hs.2],by linarith⟩
    have hdiag : (1-s) • (fun _ : Fin D.q' => (1:ℝ)) ∈ closedBall 0 (δ b) := by
      apply mem_closedBall_zero_iff.mpr
      exact (pi_norm_le_iff_of_nonneg (hδp b).le).mpr (fun i => by simpa [Real.norm_eq_abs,abs_of_nonneg hv.1] using hv.2)
    have he' : G b (ε • y) = f b s := by simpa [T,b,f,← hsid,pole_side hx'] using he
    have hvy := hGi b (closedBall_subset_closedBall (hρδ b) (hscale b (hsub hp).2)) hdiag
      (he'.trans (by simpa using (hgray b _ hv).symm))
    have hn : ‖ε • y‖ ≤ 2*ε := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hε]
      nlinarith [mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hp.2) hε.le]
    have hq : 0 < D.q' := by dsimp [SurgeryData.q']; omega
    let i : Fin D.q' := ⟨0,hq⟩
    change ε • y = (1-s) • (fun _ : Fin D.q' => (1:ℝ)) at hvy
    rw [hvy] at hn
    have hi := (norm_le_pi_norm ((1-s) • (fun _ : Fin D.q' => (1:ℝ))) i).trans hn
    simp [Real.norm_eq_abs,abs_of_nonneg hv.1] at hi
    exact ⟨(x',s),⟨hx',by linarith,hs.2⟩,rfl⟩
  · rintro _ ⟨⟨x,s⟩,⟨hx,hs,hs'⟩,rfl⟩
    let t := (1-s)/ε
    have ht : t ∈ Icc 0 2 := ⟨div_nonneg (by linarith) hε.le,(div_le_iff₀ hε).2 (by linarith)⟩
    have hst : 1-ε*t = s := by
      have h : t*ε = 1-s := div_mul_cancel₀ _ hε.ne'
      linarith [mul_comm t ε]
    have hy : t • (fun _ : Fin D.q' => (1:ℝ)) ∈ closedBall 0 2 := by
      apply mem_closedBall_zero_iff.mpr
      exact (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤2)).mpr
        fun i => by simpa [Real.norm_eq_abs,abs_of_nonneg ht.1] using ht.2
    exact ⟨⟨(x,_),⟨hx,hy⟩,(hray ⟨x,hx⟩ t ht).trans (congrArg (fun t => A (x,t)) hst)⟩,
      ⟨(x,s),⟨hx,⟨by linarith,hs'⟩⟩,rfl⟩⟩

/-- Two disjoint marked charts with spare width, one at each endpoint of the
embedded annulus, constructed directly in the original slice. -/
theorem nonempty_extendedTube_zero (D : SurgeryData d ni nr 0)
    (hA : IsPiecewiseAffineOn A (CubeBd 1 ×ˢ Icc 0 1)) (hi : InjOn A (CubeBd 1 ×ˢ Icc 0 1))
    (hu : ∀ x ∈ CubeBd 1, A (x,1) = D.u x)
    (hm : MapsTo A (CubeBd 1 ×ˢ Icc 0 1) (D.M ∩ ball 0 1)) (hd : 3 ≤ ni+nr-d) :
    Nonempty (ExtendedTube D A) := by
  obtain ⟨T,_⟩ := exists_extendedTube_zero_in D hA hi hu hm hd (fun _ => univ)
    (fun _ _ => isOpen_univ) (fun _ _ => mem_univ _)
  exact ⟨T⟩

end TopComb.MW.LinearFrame.LML
