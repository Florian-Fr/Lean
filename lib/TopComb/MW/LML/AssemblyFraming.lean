module

public import TopComb.MW.LML.AssemblyData
public import TopComb.MW.LML.TubeCube
public import TopComb.Unknot.Pair

@[expose] public section

/-!
# Changing the terminal ribbon framing

A block automorphism may move the base coordinate off the zero section. After conjugating
by a PL splitting of the diagonal, a change of the transverse block fixes the prescribed
annular ray. Its images of the entire ribbon and of its boundary are unchanged.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti

local notation "V" => fun n : ℕ => Fin n → ℝ

/-- The properties of the forward map of a ribbon automorphism used in reframing.
Its action off the zero section need not preserve the base projection. -/
structure RibbonChange (k n : ℕ) where
  map : ((Fin (k + 1) → ℝ) × (Fin n → ℝ)) → (Fin (k + 1) → ℝ) × (Fin n → ℝ)
  pl : IsPiecewiseAffineOn map (tubeDomain k n)
  bij : BijOn map (tubeDomain k n) (tubeDomain k n)
  boundary : ∀ p ∈ tubeDomain k n, ‖(map p).2‖ = 2 ↔ ‖p.2‖ = 2

namespace RibbonChange

variable {k n : ℕ}

/-- Extract a ribbon change from a PL equivalence of the ribbon that preserves its rim. -/
theorem exists_of_equiv (e : PLEquiv (tubeDomain k n) (tubeDomain k n))
    (h : e.MapsPair (CubeBd (k + 1) ×ˢ sphere 0 2) (CubeBd (k + 1) ×ˢ sphere 0 2)) :
    ∃ b : RibbonChange k n, ∀ p : tubeDomain k n, b.map p = (e.toHomeomorph p : V (k+1) × V n) := by
  obtain ⟨f, hf, he⟩ := e.exists_isPLOn_toFun
  have hto : MapsTo f (tubeDomain k n) (tubeDomain k n) := by
    intro x hx
    rw [he ⟨x, hx⟩]
    exact Subtype.coe_prop _
  refine ⟨⟨f, hf.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
    ((isCompact_sphere _ _).prod (isCompact_closedBall _ _)), ⟨hto, ?_, ?_⟩, ?_⟩, he⟩
  · intro x hx y hy hxy
    rw [he ⟨x,hx⟩, he ⟨y,hy⟩] at hxy
    exact congrArg Subtype.val (e.toHomeomorph.injective (Subtype.ext hxy))
  · intro y hy
    let x := e.toHomeomorph.symm ⟨y,hy⟩
    exact ⟨x, x.2, (he x).trans (congrArg Subtype.val (e.toHomeomorph.apply_symm_apply _))⟩
  · intro x hx
    have hp := h ⟨x,hx⟩
    change ((e.toHomeomorph ⟨x,hx⟩ : V (k+1) × V n) ∈
      CubeBd (k + 1) ×ˢ sphere 0 2) ↔ x ∈ CubeBd (k + 1) ×ˢ sphere 0 2 at hp
    have hev : f x = (e.toHomeomorph ⟨x,hx⟩ : V (k+1) × V n) := he ⟨x,hx⟩
    rw [← hev] at hp
    simpa only [mem_prod, (hto hx).1, hx.1, true_and, mem_sphere_zero_iff_norm] using hp

/-- The restriction maps the rim onto the whole rim. -/
theorem boundary_image (b : RibbonChange k n) :
    b.map '' (CubeBd (k + 1) ×ˢ sphere 0 2) = CubeBd (k + 1) ×ˢ sphere 0 2 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : x ∈ tubeDomain k n := ⟨hx.1, sphere_subset_closedBall hx.2⟩
    exact ⟨(b.bij.mapsTo hx').1,
      mem_sphere_zero_iff_norm.2 ((b.boundary x hx').2 (mem_sphere_zero_iff_norm.1 hx.2))⟩
  · intro hy
    obtain ⟨x, hx, hxy⟩ := b.bij.surjOn ⟨hy.1, sphere_subset_closedBall hy.2⟩
    have hb : ‖(b.map x).2‖ = 2 := hxy ▸ mem_sphere_zero_iff_norm.1 hy.2
    exact ⟨x, ⟨hx.1, mem_sphere_zero_iff_norm.2 ((b.boundary x hx).1 hb)⟩, hxy⟩

section Stabilize

variable {q : ℕ} {Z : Type*} (e : V q ≃ Z × V n) (b : RibbonChange k n)

/-- Keep the diagonal coordinate and apply the transverse block change to the other
coordinates, including the base coordinate. -/
def liftMap (p : V (k+1) × V q) : V (k+1) × V q :=
  let a := e p.2
  let p' := b.map (p.1, a.2)
  (p'.1, e.symm (a.1, p'.2))

variable [NormedAddCommGroup Z] (hn : ∀ y, ‖e y‖ = ‖y‖)

include hn in
private theorem split_mem {p : V (k+1) × V q} (hp : p ∈ tubeDomain k q) :
    (p.1, (e p.2).2) ∈ tubeDomain k n ∧ ‖(e p.2).1‖ ≤ 2 := by
  have h : ‖e p.2‖ ≤ 2 := (hn p.2).le.trans (mem_closedBall_zero_iff.1 hp.2)
  exact ⟨⟨hp.1, mem_closedBall_zero_iff.2 ((norm_snd_le (e p.2)).trans h)⟩,
    (norm_fst_le (e p.2)).trans h⟩

include hn in
private theorem join_mem {p : V (k+1) × V n} (hp : p ∈ tubeDomain k n) {v : Z} (hv : ‖v‖ ≤ 2) :
    (p.1, e.symm (v, p.2)) ∈ tubeDomain k q := by
  refine ⟨hp.1, mem_closedBall_zero_iff.2 ?_⟩
  rw [← hn, Equiv.apply_symm_apply, Prod.norm_def]
  exact max_le hv (mem_closedBall_zero_iff.1 hp.2)

include hn in
private theorem lift_bij : BijOn (b.liftMap e) (tubeDomain k q) (tubeDomain k q) := by
  refine ⟨fun p hp => join_mem e hn (b.bij.mapsTo (split_mem e hn hp).1) (split_mem e hn hp).2,
    ?_, ?_⟩
  · intro p hp r hr h
    have hfst := congrArg Prod.fst h
    have hsecond := congrArg (fun a : V (k+1) × V q => e a.2) h
    simp only [liftMap, Equiv.apply_symm_apply] at hsecond
    have hw := congrArg Prod.snd hsecond
    have hv := congrArg Prod.fst hsecond
    have hb : b.map (p.1, (e p.2).2) = b.map (r.1, (e r.2).2) := Prod.ext hfst hw
    have he := b.bij.injOn (split_mem e hn hp).1 (split_mem e hn hr).1 hb
    have hx := congrArg Prod.fst he
    have hw' := congrArg Prod.snd he
    exact Prod.ext hx (e.injective (Prod.ext hv hw'))
  · intro y hy
    obtain ⟨p, hp, h⟩ := b.bij.surjOn (split_mem e hn hy).1
    refine ⟨(p.1, e.symm ((e y.2).1, p.2)), join_mem e hn hp (split_mem e hn hy).2, ?_⟩
    simp only [liftMap, Equiv.apply_symm_apply, Prod.eta, h, Equiv.symm_apply_apply]

private theorem max_eq_iff_right_of_eq {v a c : ℝ} (hv : v ≤ 2) (ha : a ≤ 2) (hc : c ≤ 2)
    (h : a = 2 ↔ c = 2) : max v a = 2 ↔ max v c = 2 := by
  grind

/-- Stabilize a rank-`n` block change by the identity of a spare coordinate block, then
conjugate it to the original sup-norm cube coordinates. -/
def stabilize [NormedSpace ℝ Z] (hn : ∀ y, ‖e y‖ = ‖y‖) (he : IsPiecewiseAffineOn (⇑e) univ)
    (hi : IsPiecewiseAffineOn (⇑e.symm) univ) : RibbonChange k q where
  map := b.liftMap e
  pl := by
    have hx := isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ (V (k+1)) (V q)).toContinuousAffineMap (tubeDomain k q)
    have hy := isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.snd ℝ (V (k+1)) (V q)).toContinuousAffineMap (tubeDomain k q)
    have hsplit := isPiecewiseAffineOn_prod_iff.1 (he.comp hy (mapsTo_univ _ _))
    have hchange := isPiecewiseAffineOn_prod_iff.1
      (b.pl.comp (hx.prodMk hsplit.2) (fun _ hp => (split_mem e hn hp).1))
    exact hchange.1.prodMk (hi.comp (hsplit.1.prodMk hchange.2) (mapsTo_univ _ _))
  bij := by exact lift_bij e b hn
  boundary := by
    intro p hp
    obtain ⟨hr,hv⟩ := split_mem e hn hp
    change ‖e.symm ((e p.2).1, (b.map (p.1, (e p.2).2)).2)‖ = 2 ↔ ‖p.2‖ = 2
    rw [← hn (e.symm _), Equiv.apply_symm_apply, ← hn p.2, Prod.norm_def, Prod.norm_def]
    exact max_eq_iff_right_of_eq hv (mem_closedBall_zero_iff.1 (b.bij.mapsTo hr).2)
      (mem_closedBall_zero_iff.1 hr.2) (b.boundary _ hr)

end Stabilize

/-- Fixing the transverse zero section fixes the original diagonal annular ray pointwise. -/
theorem liftMap_ray {q : ℕ} (e : V q ≃ ℝ × V n) (b : RibbonChange k n)
    (hdiag : ∀ t : ℝ, e (fun _ => t) = (t, 0))
    (hzero : ∀ x ∈ CubeBd (k+1), b.map (x, 0) = (x, 0))
    (x : CubeBd (k+1)) (t : ℝ) :
    b.liftMap e (x, t • (fun _ => (1 : ℝ))) =
      ((x : V (k+1)), t • (fun _ => (1 : ℝ))) := by
  have hy : t • (fun _ : Fin q => (1 : ℝ)) = (fun _ => t) := by ext j; simp
  have hback : e.symm (t,0) = (fun _ => t) := e.injective (by simp [hdiag])
  simp only [liftMap, hy, hdiag, hzero _ x.2, hback]

/-- The change fixes each marked annular time pointwise. -/
def FixesRay (b : RibbonChange k n) : Prop :=
  ∀ x : CubeBd (k+1), ∀ t ∈ Icc (0 : ℝ) 2,
    b.map (x, t • (fun _ => (1 : ℝ))) = ((x : V (k+1)), t • (fun _ => (1 : ℝ)))

end RibbonChange

/-- Coordinates which straighten the entire signed diagonal and preserve each cubical radius. -/
structure RayCoordinates (q : ℕ) where
  equiv : V q ≃ ℝ × V (q-1)
  pl : IsPiecewiseAffineOn (⇑equiv) univ
  inv_pl : IsPiecewiseAffineOn (⇑equiv.symm) univ
  norm : ∀ y, ‖equiv y‖ = ‖y‖
  diagonal : ∀ t : ℝ, equiv (fun _ => t) = (t, 0)

/-- A common coordinate choice for the annular tube and the boundary of the upper disk. -/
def RayCoordinates.of_pos (q : ℕ) (hq : 0 < q) : RayCoordinates q :=
  let h := exists_rayCoordinates q hq
  ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2.1, h.choose_spec.2.2.2⟩

variable {k q : ℕ}

/-- The resulting change on the original ribbon, in the fixed coordinates. -/
def RayCoordinates.change (c : RayCoordinates q) (b : RibbonChange k (q-1)) : RibbonChange k q :=
  b.stabilize c.equiv c.norm c.pl c.inv_pl

theorem RayCoordinates.change_fixesRay (c : RayCoordinates q) (b : RibbonChange k (q-1))
    (hb : ∀ x ∈ CubeBd (k+1), b.map (x, 0) = (x, 0)) : (c.change b).FixesRay :=
  fun x t _ => b.liftMap_ray c.equiv c.diagonal hb x t

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k}
  {A : (Fin (k + 1) → ℝ) × ℝ → Fin nr → ℝ}

namespace ParametrizedTube

variable (T : ParametrizedTube D A) (b : RibbonChange k D.q')

/-- Reparametrize the same terminal tube, retaining its original endpoint and radius. -/
def reparametrize (hr : b.FixesRay) : ParametrizedTube D A where
  tube := T.tube ∘ b.map
  ε := T.ε
  ε_pos := T.ε_pos
  ε_le := T.ε_le
  pl := T.pl.comp b.pl b.bij.mapsTo
  inj := T.inj.comp b.bij.injOn b.bij.mapsTo
  mapsTo := T.mapsTo.comp b.bij.mapsTo
  off := fun _ hp => T.off _ (b.bij.mapsTo hp)
  ray := by intro x t ht; change T.tube (b.map _) = _; rw [hr x t ht, T.ray x t ht]
  terminal := by rw [Set.image_comp, b.bij.image_eq, T.terminal]

theorem reparametrize_image (hr : b.FixesRay) :
    (T.reparametrize b hr).tube '' tubeDomain k D.q' = T.tube '' tubeDomain k D.q' := by
  rw [reparametrize, Set.image_comp, b.bij.image_eq]

theorem reparametrize_boundary (hr : b.FixesRay) :
    (T.reparametrize b hr).tube '' (CubeBd (k+1) ×ˢ sphere 0 2) =
      T.tube '' (CubeBd (k+1) ×ˢ sphere 0 2) := by
  rw [reparametrize, Set.image_comp, b.boundary_image]

end ParametrizedTube

end TopComb.MW.LinearFrame.LML
