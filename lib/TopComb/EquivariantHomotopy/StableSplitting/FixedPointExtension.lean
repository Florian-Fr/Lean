module

public import TopComb.EquivariantHomotopy.StableSplitting.HomotopyExtension
public import TopComb.EquivariantHomotopy.StableSplitting.NormalizerDeformation

/-!
# Comparison of `G`-maps with maps of fixed point spaces for adjacent families

Let `G` be a finite group and `H` a subgroup, with normalizer `N` and `W = N/H`. Let `𝔉` be a set of
subgroups, closed under conjugation and passage to subgroups, which contains all proper subgroups of
`H` but not `H` itself. Let `f, f' : Z → Y` be pointed `G`-maps between pointed `G`-spaces such that

* `Y^J` is the base point for `J ∉ 𝔉` not conjugate to `H`;
* `(S^B ∧ Y)^K` is contractible for `K ∈ 𝔉`, where `B = ℂ^{G/N}`;
* `S^B ∧ Z` is a pointed `G`-complex.

If the maps `f^H, f'^H : Z^H → Y^H` are homotopic as pointed `W`-maps, then `S^B ∧ f` and `S^B ∧ f'`
are homotopic as pointed `G`-maps (`TopComb.homotopic_of_fixedPoints`). This is the uniqueness part
of the comparison of the terms of adjacent families in the proof of the splitting theorem of
T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II(7.7).
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval OnePoint

namespace TopComb

universe u v

/-- If only the base point of `Y` is fixed by `J`, then only the base point of `S ∧ Y` is fixed
by `J`. -/
theorem Smash.eq_base_of_fixed {G S Y : Type*} [Group G] [MulAction G S]
    {s₀ : S} {hs₀ : ∀ g : G, g • s₀ = s₀} [MulAction G Y] {y₀ : Y}
    {hy₀ : ∀ g : G, g • y₀ = y₀} {J : Subgroup G} (hJ : ∀ y : Y, (∀ k ∈ J, k • y = y) → y = y₀)
    {p : Smash hs₀ hy₀} (hp : ∀ k ∈ J, k • p = p) : p = Smash.base := by
  induction p using Smash.mk_induction with
  | h s y =>
    by_cases h : (s, y) ∈ wedgeSubMulAction hs₀ hy₀
    · exact Collapse.mk_of_mem h
    · rw [hJ y fun k hk ↦ (congrArg Prod.snd ((Collapse.mk_eq_mk_iff h).1 (hp k hk).symm)).symm,
        Smash.mk_right]

variable {G : Type v} [Group G] [Finite G] {H : Subgroup G}

local notation "𝒩" => Subgroup.normalizer (H : Set G)

/-- A subgroup of a finite group which is contained in a conjugate is equal to it. -/
theorem map_conj_eq_of_le (g : G) (h : H ≤ H.map (MulAut.conj g).toMonoidHom) :
    H.map (MulAut.conj g).toMonoidHom = H :=
  (SetLike.coe_injective <| Set.eq_of_subset_of_ncard_le h (by
    rw [Subgroup.coe_map]
    exact Set.ncard_image_le) (Set.toFinite _)).symm

/-- An element `g` with `H ≤ g H g⁻¹` normalizes `H`. -/
theorem mem_normalizer_of_le_map_conj (g : G) (h : H ≤ H.map (MulAut.conj g).toMonoidHom) :
    g ∈ 𝒩 := by
  have h1 := map_conj_eq_of_le g h
  refine Subgroup.mem_normalizer_iff.2 fun k ↦ ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
  · change k ∈ H at hk
    rw [← h1]
    exact ⟨k, hk, rfl⟩
  · change g * k * g⁻¹ ∈ H at hk
    rw [← h1] at hk
    obtain ⟨l, hl, hlk⟩ := hk
    have : l = k := (MulAut.conj g).injective hlk
    exact this ▸ hl

variable [TopologicalSpace G]
  {Z₀ Y₀ : Type*} {Z : Type u} {Y : Type*} [TopologicalSpace Z₀]
  [MulAction (NormalizerQuotient H) Z₀] {z₀' : Z₀}
  [TopologicalSpace Y₀]
  [MulAction (NormalizerQuotient H) Y₀] {y₀' : Y₀}
  [TopologicalSpace Z] [MulAction G Z] {z₀ : Z}
  (hz₀ : ∀ g : G, g • z₀ = z₀) [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  (hy₀ : ∀ g : G, g • y₀ = y₀)

/-- **Uniqueness of a `G`-map with given map of `H`-fixed points**, for adjacent families of
subgroups, after suspension with `S^B`, `B = ℂ^{G/N}`. -/
theorem homotopic_of_fixedPoints (hz : ∀ w : NormalizerQuotient H, w • z₀' = z₀')
    (hy : ∀ w : NormalizerQuotient H, w • y₀' = y₀')
    (j : FixedModel (weylProj H) z₀' z₀) (i : FixedModel (weylProj H) y₀' y₀)
    [T2Space (RepSuspension G (OrbitRep 𝒩) hz₀)]
    [ContinuousSMul G (RepSuspension G (OrbitRep 𝒩) hz₀)]
    [ContinuousSMul G (RepSuspension G (OrbitRep 𝒩) hy₀)]
    (K : RelGCWComplex G (univ : Set (RepSuspension G (OrbitRep 𝒩) hz₀)) {Smash.base})
    {𝔉 : Set (Subgroup G)} (hconj : ∀ L, ∀ g : G, L.map (MulAut.conj g).toMonoidHom ∈ 𝔉 → L ∈ 𝔉)
    (hsub : ∀ L ∈ 𝔉, ∀ L', L' ≤ L → L' ∈ 𝔉) (hH : H ∉ 𝔉) (hlt : ∀ L < H, L ∈ 𝔉)
    (hY1 : ∀ J ∉ 𝔉, (∀ g : G, J ≠ H.map (MulAut.conj g).toMonoidHom) →
      ∀ y : Y, (∀ k ∈ J, k • y = y) → y = y₀)
    (hY2 : ∀ L ∈ 𝔉, ContractibleSpace
      (MulAction.fixedPoints L (RepSuspension G (OrbitRep 𝒩) hy₀)))
    {f f' : PointedEquivariantMap G Z Y z₀ y₀}
    {f₀ f₀' : PointedEquivariantMap (NormalizerQuotient H) Z₀ Y₀ z₀' y₀'}
    (hf : ∀ z, i.toMap (f₀.1 z) = f.1 (j.toMap z)) (hf' : ∀ z, i.toMap (f₀'.1 z) = f'.1 (j.toMap z))
    (h : PointedEquivariantHomotopic f₀ f₀') :
    PointedEquivariantHomotopic (repSmashMap hz₀ hy₀ (OrbitRep 𝒩) f)
      (repSmashMap hz₀ hy₀ (OrbitRep 𝒩) f') := by
  classical
  let E := RepSuspension G (OrbitRep 𝒩) hz₀
  let Q := RepSuspension G (OrbitRep 𝒩) hy₀
  obtain ⟨M, ιA, hA⟩ := exists_fixedRep (weylProj_surjective H) (OrbitRep 𝒩)
  -- a proper overgroup `J` of `H` is not in `𝔉` and not conjugate to `H`
  have hover : ∀ J : Subgroup G, H < J → ∀ y : Y, (∀ k ∈ J, k • y = y) → y = y₀ := fun J hJ ↦
    hY1 J (fun h ↦ hH (hsub J h H hJ.le)) fun g hg ↦
      hJ.ne ((map_conj_eq_of_le g (hg ▸ hJ.le)).symm.trans hg.symm)
  have hbad : ∀ (g : PointedEquivariantMap G Z Y z₀ y₀)
      (g₀ : PointedEquivariantMap (NormalizerQuotient H) Z₀ Y₀ z₀' y₀'),
      (∀ z, i.toMap (g₀.1 z) = g.1 (j.toMap z)) → ∀ J : Subgroup G, ¬ J ≤ 𝒩 →
      ∀ (a : M.Space) (z : Z₀), J ≤ MulAction.stabilizer G (ιA a) →
        J ≤ MulAction.stabilizer G (j.toMap z) → g₀.1 z = y₀' := by
    intro g g₀ hg J hJ a z _ hz
    have h1 : H < J ⊔ H := lt_of_le_of_ne le_sup_right fun h ↦ hJ
      ((le_sup_left.trans h.symm.le).trans Subgroup.le_normalizer)
    have h2 : J ⊔ H ≤ MulAction.stabilizer G (j.toMap z) := sup_le hz fun k hk ↦
      j.smul_toMap (k := ⟨k, Subgroup.le_normalizer hk⟩) (weylProj_eq_one_iff.2 hk) z
    refine i.eq_base_iff.1 ((hg z).trans (hover _ h1 _ fun k hk ↦ ?_))
    exact (g.1.map_smul k _).symm.trans (congrArg _ (h2 hk))
  obtain ⟨L, hL0, hL1, hLb, hLG, hLJ⟩ := exists_homotopy_off_normalizer hz hy j.toMap hA h
    (hbad f f₀ hf) (hbad f' f₀' hf')
  let lam := hA.susp hz (resFix 𝒩 hz₀) j
  let kap := hA.susp hy (resFix 𝒩 hy₀) i
  let l : RepSuspension (NormalizerQuotient H) M.Space hz → E := fun s ↦
    (ofRes 𝒩 hz₀ (OrbitRep 𝒩)).1 (lam.toMap s)
  let k : RepSuspension (NormalizerQuotient H) M.Space hy → Q := fun s ↦
    (ofRes 𝒩 hy₀ (OrbitRep 𝒩)).1 (kap.toMap s)
  have hlc : IsClosedEmbedding l :=
    (Homeomorph.isClosedEmbedding ⟨⟨(ofRes 𝒩 hz₀ (OrbitRep 𝒩)).1, (toRes 𝒩 hz₀ (OrbitRep 𝒩)).1,
      toRes_ofRes 𝒩 hz₀, ofRes_toRes 𝒩 hz₀⟩, (ofRes 𝒩 hz₀ (OrbitRep 𝒩)).1.continuous,
        (toRes 𝒩 hz₀ (OrbitRep 𝒩)).1.continuous⟩).comp lam.isClosedEmbedding
  have hkc : Continuous k := (ofRes 𝒩 hy₀ (OrbitRep 𝒩)).1.continuous.comp kap.toMap.continuous
  have hkinj : Function.Injective k :=
    (Function.LeftInverse.injective (toRes_ofRes 𝒩 hy₀)).comp kap.injective
  have hkb : k Smash.base = Smash.base := rfl
  have hlG : ∀ (n : 𝒩) s, l (weylProj H n • s) = (n : G) • l s := fun n s ↦
    (congrArg _ (lam.map_smul n s)).trans ((ofRes 𝒩 hz₀ (OrbitRep 𝒩)).1.map_smul n _)
  have hkG : ∀ (n : 𝒩) s, k (weylProj H n • s) = (n : G) • k s := fun n s ↦
    (congrArg _ (kap.map_smul n s)).trans ((ofRes 𝒩 hy₀ (OrbitRep 𝒩)).1.map_smul n _)
  have hlH : ∀ s, H ≤ MulAction.stabilizer G (l s) := fun s h hh ↦ by
    have h1 := hlG ⟨h, Subgroup.le_normalizer hh⟩ s
    rw [weylProj_eq_one_iff.2 hh, one_smul] at h1
    exact h1.symm
  have hlex : ∀ e : E, H ≤ MulAction.stabilizer G e → ∃ s, l s = e := fun e he ↦ by
    obtain ⟨s, hs⟩ := lam.exists_eq ((toRes 𝒩 hz₀ (OrbitRep 𝒩)).1 e) fun n hn ↦
      ((toRes 𝒩 hz₀ (OrbitRep 𝒩)).1.map_smul n e).symm.trans
        (congrArg _ (he (weylProj_eq_one_iff.1 hn)))
    exact ⟨s, (congrArg _ hs).trans (ofRes_toRes 𝒩 hz₀ e)⟩
  -- the homotopy is constant at the points with larger isotropy group
  have hstar : ∀ t s, MulAction.stabilizer G (l s) ≠ H → L (t, s) = Smash.base := by
    intro t s hs
    set J := MulAction.stabilizer G (l s) with hJdef
    have hJ : H < J := lt_of_le_of_ne (hlH s) (Ne.symm hs)
    by_cases hJN : J ≤ 𝒩
    · refine hkinj ((Smash.eq_base_of_fixed (hover J hJ) fun g hg ↦ ?_).trans hkb.symm)
      have h1 : weylProj H ⟨g, hJN hg⟩ • s = s := hlc.injective ((hlG ⟨g, hJN hg⟩ s).trans hg)
      rw [← hkG ⟨g, hJN hg⟩, ← hLG, h1]
    · induction s using RepSuspension.induction with
      | hbase => exact hLb t
      | hmk a z =>
        by_cases hw : ((ιA a : OrbitRep 𝒩) : OnePoint (OrbitRep 𝒩)) = ∞ ∨ j.toMap z = z₀
        · rcases hw with hw | hw
          · exact absurd hw (OnePoint.coe_ne_infty _)
          · rw [j.eq_base_iff.1 hw, Smash.mk_right]
            exact hLb t
        · have h1 : ∀ g ∈ J, g • ιA a = ιA a ∧ g • j.toMap z = j.toMap z := fun g hg ↦ by
            have h2 := (Collapse.mk_eq_mk_iff (E := wedgeSubMulAction onePoint_smul_infty hz₀)
              (x := (((ιA a : OrbitRep 𝒩) : OnePoint (OrbitRep 𝒩)), j.toMap z)) hw).1
                (show _ from (show g • l (Smash.mk (a : OnePoint M.Space) z) = _ from hg).symm)
            exact ⟨(OnePoint.coe_injective (congrArg Prod.fst h2)).symm,
              (congrArg Prod.snd h2).symm⟩
          exact hLJ t J hJN a z (fun g hg ↦ (h1 g hg).1) fun g hg ↦ (h1 g hg).2
  have hwd : ∀ t (g g' : G) s s', g' • l s' = g • l s →
      g' • k (L (t, s')) = g • k (L (t, s)) := by
    intro t g g' s s' hgs
    have h1 : l s' = (g'⁻¹ * g) • l s := by rw [mul_smul, ← hgs, inv_smul_smul]
    have h2 := MulAction.stabilizer_smul_eq_stabilizer_map_conj (g'⁻¹ * g) (l s)
    rw [← h1] at h2
    by_cases hs : MulAction.stabilizer G (l s) = H
    · have h3 : g'⁻¹ * g ∈ 𝒩 := mem_normalizer_of_le_map_conj _ (by
        have := hlH s'
        rwa [h2, hs] at this)
      have h4 : s' = weylProj H ⟨_, h3⟩ • s := hlc.injective (h1.trans (hlG ⟨_, h3⟩ s).symm)
      rw [h4, hLG, hkG, smul_smul, mul_inv_cancel_left]
    · have h3 : MulAction.stabilizer G (l s') ≠ H := fun h ↦ hs (by
        have h5 : MulAction.stabilizer G (l s) = H.map (MulAut.conj (g'⁻¹ * g)⁻¹).toMonoidHom := by
          have h7 : (g'⁻¹ * g)⁻¹ • l s' = l s := by rw [h1, inv_smul_smul]
          exact (congrArg (MulAction.stabilizer G) h7).symm.trans
            ((MulAction.stabilizer_smul_eq_stabilizer_map_conj _ _).trans (congrArg _ h))
        rw [h5]
        exact map_conj_eq_of_le _ (h5 ▸ hlH s))
      rw [hstar t s hs, hstar t s' h3, hkb, Smash.smul_base, Smash.smul_base]
  let m : I × E → Q := fun p ↦ if h : ∃ q : G × RepSuspension (NormalizerQuotient H) M.Space hz,
    q.1 • l q.2 = p.2 then h.choose.1 • k (L (p.1, h.choose.2)) else Smash.base
  have hm : ∀ t g s, m (t, g • l s) = g • k (L (t, s)) := fun t g s ↦ by
    have h : ∃ q : G × RepSuspension (NormalizerQuotient H) M.Space hz,
      q.1 • l q.2 = g • l s := ⟨(g, s), rfl⟩
    exact (dite_eq_left h).trans (hwd t _ _ _ _ h.choose_spec)
  have hmD : ∀ t e, (∀ g : G, MulAction.stabilizer G e ≠ H.map (MulAut.conj g).toMonoidHom) →
      m (t, e) = Smash.base := fun t e he ↦ by
    by_cases h : ∃ q : G × RepSuspension (NormalizerQuotient H) M.Space hz, q.1 • l q.2 = e
    · obtain ⟨⟨g, s⟩, rfl⟩ := h
      refine (hm t g s).trans ?_
      rw [hstar t s fun h ↦ he g ?_, hkb, Smash.smul_base]
      exact (MulAction.stabilizer_smul_eq_stabilizer_map_conj g (l s)).trans (congrArg _ h)
    · exact dite_eq_right h
  have hcase : ∀ e : E, ∀ g : G, MulAction.stabilizer G e = H.map (MulAut.conj g).toMonoidHom →
      ∃ s, g • l s = e := fun e g he ↦ by
    obtain ⟨s, hs⟩ := hlex (g⁻¹ • e) (by
      rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj, he]
      rintro x hx
      exact ⟨g * x * g⁻¹, ⟨x, hx, rfl⟩, by simp [mul_assoc]⟩)
    exact ⟨s, by rw [hs, smul_inv_smul]⟩
  have hends : ∀ (g : PointedEquivariantMap G Z Y z₀ y₀)
      (g₀ : PointedEquivariantMap (NormalizerQuotient H) Z₀ Y₀ z₀' y₀'),
      (∀ z, i.toMap (g₀.1 z) = g.1 (j.toMap z)) → ∀ t : I,
      (∀ p, L (t, p) = (repSmashMap hz hy M.Space g₀).1 p) →
      ∀ e : E, MulAction.stabilizer G e ∉ 𝔉 →
        m (t, e) = (repSmashMap hz₀ hy₀ (OrbitRep 𝒩) g).1 e := by
    intro g g₀ hg t ht e he
    by_cases hc : ∃ x : G, MulAction.stabilizer G e = H.map (MulAut.conj x).toMonoidHom
    · obtain ⟨x, hx⟩ := hc
      obtain ⟨s, rfl⟩ := hcase e x hx
      rw [hm, ht]
      refine Eq.trans ?_ ((repSmashMap hz₀ hy₀ (OrbitRep 𝒩) g).1.map_smul x (l s)).symm
      refine congrArg (x • ·) ?_
      induction s using Smash.mk_induction with
      | h a z => exact congrArg (Smash.mk (OnePoint.map ιA a)) (hg z)
    · push Not at hc
      rw [hmD t e hc]
      refine (Smash.eq_base_of_fixed (hY1 _ he hc) fun x hx ↦ ?_).symm
      exact ((repSmashMap hz₀ hy₀ (OrbitRep 𝒩) g).1.map_smul x e).symm.trans (congrArg _ hx)
  refine homotopic_of_isotropyIn K Smash.smul_base Smash.smul_base hconj hsub hY2 _ _ m ?_ ?_
    (hends f f₀ hf 0 hL0) (hends f' f₀' hf' 1 hL1) ?_
  · let D : Set E := RelGCWComplex.isotropyIn
      {J | J ∉ 𝔉 ∧ ∀ g : G, J ≠ H.map (MulAut.conj g).toMonoidHom}
    have hD : IsClosed D := isClosed_isotropyIn_of_finite fun J hJ J' hJJ' ↦
      ⟨fun h ↦ hJ.1 (hsub J' h J hJJ'), fun g hg ↦ by
        have h1 : J < J' := lt_of_le_of_ne hJJ' fun h ↦ hJ.2 g (h.trans hg)
        refine hJ.1 (hconj J g⁻¹ (hlt _ ?_))
        have h2 : J'.map (MulAut.conj g⁻¹).toMonoidHom = H := by
          rw [hg]
          ext x
          constructor
          · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
            simpa [mul_assoc] using hy
          · intro hx
            exact ⟨g * x * g⁻¹, ⟨x, hx, rfl⟩, by simp [mul_assoc]⟩
        rw [← h2]
        exact Subgroup.map_lt_map_iff_of_injective (MulAut.conj g⁻¹).injective |>.2 h1⟩
    let C : G → Set (I × E) := fun g ↦ range fun p : I × _ ↦ (p.1, g • l p.2)
    have hCe : ∀ g : G, IsClosedEmbedding fun p : I × RepSuspension _ M.Space hz ↦
        (p.1, g • l p.2) := fun g ↦ by
      have h1 : IsClosedEmbedding fun e : E ↦ g • e :=
        .of_continuous_injective_isClosedMap (continuous_const_smul g) (MulAction.injective g)
          (isClosedMap_smul g)
      exact IsClosedEmbedding.id.prodMap (h1.comp hlc)
    have hCm : ∀ g, ContinuousOn m (C g) := fun g ↦ by
      rw [continuousOn_iff_continuous_domRestrict]
      have h1 : Continuous fun p : I × RepSuspension (NormalizerQuotient H) M.Space hz ↦
          g • k (L (p.1, p.2)) := (continuous_const_smul g).comp (hkc.comp L.continuous)
      refine (h1.comp (hCe g).isEmbedding.toHomeomorph.symm.continuous).congr fun x ↦ ?_
      obtain ⟨p, rfl⟩ := (hCe g).isEmbedding.toHomeomorph.surjective x
      rw [Function.comp_apply, Homeomorph.symm_apply_apply]
      exact (hm p.1 g p.2).symm
    have hDm : ContinuousOn m (univ ×ˢ D) :=
      continuousOn_const.congr fun p hp ↦ hmD p.1 p.2 hp.2.2
    refine (((locallyFinite_of_finite C).continuousOn_iUnion (fun g ↦ (hCe g).isClosed_range)
      hCm).union_of_isClosed hDm (isClosed_iUnion_of_finite fun g ↦ (hCe g).isClosed_range)
        (isClosed_univ.prod hD)).mono ?_
    rintro ⟨t, e⟩ he
    by_cases hc : ∃ x : G, MulAction.stabilizer G e = H.map (MulAut.conj x).toMonoidHom
    · obtain ⟨x, hx⟩ := hc
      obtain ⟨s, rfl⟩ := hcase e x hx
      exact .inl (mem_iUnion.2 ⟨x, (t, s), rfl⟩)
    · push Not at hc
      exact .inr ⟨mem_univ _, he, hc⟩
  · intro t g e _
    by_cases hc : ∃ x : G, MulAction.stabilizer G e = H.map (MulAut.conj x).toMonoidHom
    · obtain ⟨x, hx⟩ := hc
      obtain ⟨s, rfl⟩ := hcase e x hx
      rw [hm, smul_smul, hm, smul_smul]
    · push Not at hc
      rw [hmD t e hc, hmD t (g • e) fun x hx ↦ ?_, Smash.smul_base]
      refine hc (g⁻¹ * x) ?_
      rw [← inv_smul_smul g e, MulAction.stabilizer_smul_eq_stabilizer_map_conj, hx,
        Subgroup.map_map]
      congr 1
      ext y
      simp [mul_assoc]
  · intro _ t
    have h1 := hm t 1 Smash.base
    rw [hLb, hkb, one_smul, one_smul] at h1
    exact h1

end TopComb
