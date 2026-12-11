module

public import TopComb.MW.LML.ZeroSphere
public import TopComb.MW.LML.BlockFraming
public import TopComb.MW.LML.AssemblyDiskConcordance

@[expose] public section

/-!
# The two end disks in surgery dimension zero

A product-block automorphism over the zero-sphere acts by one PL disk
automorphism at each pole. A concordance between those end maps therefore
gives an extension over the required disk product, with its prescribed values.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Geometry TauCeti
local notation "V" => fun n : ℕ => Fin n → ℝ
variable {n : ℕ}

/-- Every block of the base triangulation over a zero-sphere is a singleton.
Hence a product-block automorphism preserves each individual end disk. -/
theorem BlockRim.fixed_base (δ : BlockRim 0 n) (u : diskRim 0 n) :
    (δ.val.toHomeomorph u).val.1 = u.val.1 := by
  obtain ⟨K,hK,hblock⟩ := δ.property.blocks
  obtain ⟨s,hs,hu⟩ := SimplicialComplex.mem_space_iff.1 (hK.2.symm ▸ u.2.1)
  have hf : (convexHull ℝ (s : Set (V 1))).Finite :=
    ZeroSphere.finite.subset (hK.2 ▸ K.convexHull_subset_space hs)
  have hss := (convex_convexHull ℝ (s : Set (V 1))).isPreconnected.isDiscrete_iff_subsingleton.1 hf.isDiscrete
  exact hss ((hblock s hs u).2 ⟨hu,u.2.2⟩).1 hu

def endFiber (x : CubeBd 1) (n : ℕ) : Set (V 1 × V n) := {(x : V 1)} ×ˢ Cube n

def endFiberEquiv (x : CubeBd 1) (n : ℕ) : PLEquiv (Cube n) (endFiber x n) :=
  let f := (ContinuousAffineMap.const ℝ (V n) (x : V 1)).prod (ContinuousAffineMap.id ℝ (V n))
  let g := (ContinuousLinearMap.snd ℝ (V 1) (V n)).toContinuousAffineMap
  PLEquiv.ofInverse f g (isPLOn_continuousAffineMap f _) (isPLOn_continuousAffineMap g _)
    (fun _ hu => ⟨rfl,hu⟩) (fun _ hu => hu.2) (fun _ _ => rfl) (fun _ hu => Prod.ext hu.1.symm rfl)

theorem endSub (x : CubeBd 1) (n : ℕ) : endFiber x n ⊆ diskRim 0 n :=
  fun _ hu => ⟨hu.1.symm ▸ x.2,hu.2⟩

theorem endPair (δ : BlockRim 0 n) (x : CubeBd 1) :
    δ.val.MapsPair (endFiber x n) (endFiber x n) := fun u => by
  change ((δ.val.toHomeomorph u).val.1 = x.val ∧ _) ↔ (u.val.1 = x.val ∧ _)
  rw [δ.fixed_base u]
  exact ⟨fun h => ⟨h.1,u.2.2⟩, fun h => ⟨h.1,(δ.val.toHomeomorph u).2.2⟩⟩

/-- The automorphism on a specified end disk in the original normalized disk coordinates. -/
def BlockRim.endMap (δ : BlockRim 0 n) (x : CubeBd 1) : PLEquiv (Cube n) (Cube n) :=
  ((endFiberEquiv x n).trans (δ.val.restrictPair (endSub x n) (endSub x n) (endPair δ x))).trans
    (endFiberEquiv x n).symm

theorem BlockRim.endMap_apply (δ : BlockRim 0 n) (x : CubeBd 1) (y : Cube n) :
    (δ.val.toHomeomorph ⟨(x,y),x.2,y.2⟩ : V 1 × V n) = (x.val,((δ.endMap x).toHomeomorph y : V n)) := by
  refine Prod.ext (δ.fixed_base _) ?_
  change _ = ((δ.val.restrictPair (endSub x n) (endSub x n) (endPair δ x)).toHomeomorph
    ((endFiberEquiv x n).toHomeomorph y)).val.2
  rw [PLEquiv.restrictPair_apply]
  rfl

/-- Parameter interchange takes the required disk product onto the concordance column. -/
def zeroColumn (n : ℕ) : PLEquiv (Cube 1 ×ˢ Cube n) (symmetricColumn n) := by
  let t := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
    (ContinuousLinearMap.fst ℝ (V 1) (V n))
  let f := (ContinuousLinearMap.snd ℝ (V 1) (V n)).prod t
  let c : ℝ →L[ℝ] V 1 := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
  let g := (c.comp (ContinuousLinearMap.snd ℝ (V n) ℝ)).prod (ContinuousLinearMap.fst ℝ (V n) ℝ)
  refine PLEquiv.ofInverse f g (isPLOn_continuousAffineMap f.toContinuousAffineMap _)
    (isPLOn_continuousAffineMap g.toContinuousAffineMap _) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨x,y⟩ ⟨hx,hy⟩
    rw [symmetricColumn_eq_prod]
    exact ⟨hy,abs_le.1 ((norm_le_pi_norm x 0).trans (mem_closedBall_zero_iff.1 hx))⟩
  · rintro ⟨y,s⟩ h
    rw [symmetricColumn_eq_prod] at h
    refine ⟨mem_closedBall_zero_iff.2 ?_,h.1⟩
    change ‖fun _ : Fin 1 => s‖ ≤ 1
    rw [pi_norm_const,Real.norm_eq_abs]; exact abs_le.2 h.2
  · rintro ⟨x,y⟩ _
    exact Prod.ext (funext fun i => congrArg x (Subsingleton.elim 0 i)) rfl

/-- Concordant maps of the two end disks give precisely the required extension. -/
theorem rimExtends_zero_of_diskConcordance {δ : PLEquiv (diskRim 0 n) (diskRim 0 n)}
    (f : Bool → PLEquiv (Cube n) (Cube n))
    (hmatch : ∀ b (y : Cube n), (δ.toHomeomorph ⟨(ZeroSphere.pole b,y),ZeroSphere.pole_mem b,y.2⟩ : V 1 × V n) =
      (ZeroSphere.pole b, ((f b).toHomeomorph y : V n))) (hc : DiskConcordant (f false) (f true)) : RimExtends δ := by
  obtain ⟨G,h0,h1⟩ := hc
  let e := zeroColumn n
  refine ⟨(e.trans G).trans e.symm,?_⟩
  rintro ⟨⟨x,y⟩,hx,hy⟩
  obtain ⟨b,rfl⟩ : ∃ b, ZeroSphere.pole b = x := ⟨_,ZeroSphere.pole_side hx⟩
  rw [hmatch b ⟨y,hy⟩]
  cases b
  · change ((fun _ : Fin 1 => (G.toHomeomorph ⟨(y,-1),_⟩).val.2),(G.toHomeomorph ⟨(y,-1),_⟩).val.1) = _
    rw [h0 ⟨y,hy⟩]
    rfl
  · change ((fun _ : Fin 1 => (G.toHomeomorph ⟨(y,1),_⟩).val.2),(G.toHomeomorph ⟨(y,1),_⟩).val.1) = _
    rw [h1 ⟨y,hy⟩]
    rfl

end TopComb.MW.LinearFrame.LML
