module

public import TopComb.MW.LML.TubeEquatorSide
public import TopComb.Unknot.LMLHudsonSphereCut
public import TopComb.PLMfd.NbhdCompareFix
public import TopComb.MW.LML.CubeShell

@[expose] public section

/-! # Matching the small cap edge while preserving the outer clutching map -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML.TubeEquator

open Set Metric Filter Topology TauCeti UKCollar

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- An ambient change preserves the original map on the marked set of height
one, and carries a single small level to itself on the whole polyhedron. -/
theorem eventually_fix_level {P N A : Set E} (hP : IsCompactPolyhedron P)
    (hN : IsCompactPolyhedron N) (np : N ⊆ P) (hA : IsCompactPolyhedron A) (ap : A ⊆ P)
    (g : PLEquiv P P) (gm : g.MapsPair N N) (ga : g.MapsPair A A) {ρ : E → ℝ} (pl : TauCeti.IsPLOn ρ P)
    (nn : ∀ z ∈ P, 0 ≤ ρ z) (zero : ∀ z : P, ρ (g.toHomeomorph z)=0 ↔ ρ z=0)
    (one : ∀ z ∈ A, ρ z=1) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ G : PLEquiv P P, G.MapsPair N N ∧
      (∀ z : P, z.val ∈ A → G.toHomeomorph z=g.toHomeomorph z) ∧
      ∀ z : P, (ρ (G.toHomeomorph z) ≤ r ↔ ρ z ≤ r) ∧ (ρ (G.toHomeomorph z) < r ↔ ρ z < r) := by
  classical
  obtain ⟨_,v,_,hv,_,hm,_,_,_,ev⟩ := UKCollar.exists_maps' g
  let θ := ρ ∘ v
  have zero' (z : P) : θ z.val=0 ↔ ρ z.val=0 := by
    change ρ (v z.val)=0 ↔ _
    rw [ev _ z.2]
    have e := zero (g.toHomeomorph.symm z)
    rw [Homeomorph.apply_symm_apply] at e
    exact e.symm
  have agree (z : E) (hz : z ∈ A) : θ z = ρ z := by
    let u : P := ⟨z,ap hz⟩
    have hy : (g.toHomeomorph.symm u).val ∈ A := (ga (g.toHomeomorph.symm u)).1 (by rw [Homeomorph.apply_symm_apply];exact hz)
    change ρ (v z)=ρ z
    rw [ev _ u.2,one _ hy,one _ hz]
  have h := eventually_exists_sublevel_equiv_fix_agree hP (pl.comp hv hm) pl
    (fun z hz => nn _ (hm hz)) nn (fun z hz => zero' ⟨z,hz⟩)
    (V:=fun _ : Unit => N) (fun _ => hN) (fun _ => np) hA ap agree
  filter_upwards [h] with r hr
  obtain ⟨f,fi,hf,hi,mf,mi,li,ri,lev,mark,fix⟩ := hr
  let u := PLEquiv.ofInverse f fi hf hi mf mi li ri
  let G := g.trans u
  have value (z : P) : (G.toHomeomorph z).val = f (g.toHomeomorph z) := rfl
  refine ⟨G,fun z => (mark () _ (g.toHomeomorph z).2).trans (gm z),
    fun z hz => Subtype.ext ((value z).trans (fix _ ((ga z).2 hz)).1),fun z => ?_⟩
  have e := lev _ (g.toHomeomorph z).2
  have inv : v (g.toHomeomorph z)=z.val := (ev _ (g.toHomeomorph z).2).trans (congrArg Subtype.val (g.toHomeomorph.symm_apply_apply z))
  change (ρ (v (g.toHomeomorph z)) ≤ r ↔ _) ∧ (ρ (v (g.toHomeomorph z)) < r ↔ _) at e
  rw [inv] at e
  exact ⟨e.1.symm,e.2.symm⟩

local notation "V" => fun n : ℕ => Fin n → ℝ
local notation "W" => fun k m : ℕ => V (k+1) × V m

variable {k m : ℕ}

def north (z : W k m) : W k (m+1) := (z.1,Fin.snoc z.2 1)
def down (z : W k (m+1)) : W k m := (z.1,Fin.init z.2)

theorem down_north (z : W k m) : down (north z)=z := by simp [down,north,Fin.init_snoc]

theorem isPLOn_north (A : Set (W k m)) : TauCeti.IsPLOn north A :=
  ((isPLOn_continuousAffineMap (blockSnocLinear k m).toContinuousLinearMap.toContinuousAffineMap univ).comp
    ((isPLOn_id _).prodMk (isPLOn_const' (1:ℝ) _)) (mapsTo_univ _ _))

theorem northEquiv (A : Set (W k m)) : ∃ e : PLEquiv A (north '' A), ∀ z : A, (e.toHomeomorph z).val=north z.val := by
  let l := (ContinuousLinearMap.fst ℝ (W k m) ℝ).comp (blockUnsnocLinear k m).toContinuousLinearMap
  let e : PLEquiv A (north '' A) := PLEquiv.ofInverse north down (isPLOn_north _) (isPLOn_continuousAffineMap l.toContinuousAffineMap _)
    (fun _ hz => mem_image_of_mem _ hz) (by rintro _ ⟨z,hz,rfl⟩;rwa [down_north]) (fun z _ => down_north z)
    (by rintro _ ⟨z,_,rfl⟩; exact congrArg north (down_north z))
  exact ⟨e,fun _ => rfl⟩

abbrev wall (k m : ℕ) := north '' diskRim k m
abbrev outerEdge (k m : ℕ) := north '' (CubeBd (k+1) ×ˢ CubeBd m)
abbrev cup (k m : ℕ) (r : ℝ) := north '' ((Cube (k+1) ×ˢ sphere (0 : V m) r) ∪ (CubeBd (k+1) ×ˢ cubeShell m r))

def height (z : W k (m+1)) : ℝ := TopComb.MW.LML.sphereCutHeight m z.2

theorem height_north (z : W k m) : height (north z)=‖z.2‖ := by
  change max ‖Fin.init (Fin.snoc z.2 (1:ℝ) : V (m+1))‖ (1-(Fin.snoc z.2 (1:ℝ) : V (m+1)) (Fin.last m))=‖z.2‖
  simp [Fin.init_snoc,norm_nonneg]

theorem face_mem {z : W k m} (hx : z.1 ∈ Cube (k+1)) (hy : z.2 ∈ Cube m) : north z ∈ side k m :=
  ⟨hx,mem_sphere_iff_exists.2 ⟨mem_closedBall_iff_abs.1 (snoc_mem_cube.2 ⟨hy,by norm_num⟩), Fin.last _,by simp [north]⟩⟩

theorem cup_mem_iff {r : ℝ} (hr : r<1) (z : side k m) : z.val ∈ cup k m r ↔
    height z.val=r ∨ z.val ∈ wall k m ∧ r ≤ height z.val := by
  constructor
  · rintro ⟨w,hw,eq⟩
    rw [← eq,height_north]
    rcases hw with h|h
    · exact Or.inl (mem_sphere_zero_iff_norm.1 h.2)
    · exact Or.inr ⟨⟨_,⟨h.1,mem_closedBall_zero_iff.2 h.2.2⟩,rfl⟩,h.2.1⟩
  · rintro (he|⟨⟨w,hw,eq⟩,hh⟩)
    · have last : z.val.2 (Fin.last m)=1 := TopComb.MW.LML.sphereCut_last z.2.2 hr he.le
      have e : north (down z.val)=z.val := by
        refine Prod.ext (by rfl) ?_
        change (Fin.snoc (Fin.init z.val.2) (1:ℝ) : V (m+1))=z.val.2
        rw [←last,Fin.snoc_init_self]
      exact ⟨_,Or.inl ⟨z.2.1,mem_sphere_zero_iff_norm.2 ((height_north _).symm.trans ((congrArg height e).trans he))⟩,e⟩
    · exact ⟨w,Or.inr ⟨hw.1,⟨hh.trans_eq ((congrArg height eq).symm.trans (height_north w)),mem_closedBall_zero_iff.1 hw.2⟩⟩,eq⟩

end TopComb.MW.LinearFrame.LML.TubeEquator
