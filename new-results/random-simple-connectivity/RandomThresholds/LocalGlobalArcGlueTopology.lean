import RandomThresholds.LocalGlobalTriangleArc

/-! A two-piece compact gluing along a proper consecutive boundary
arc is a disk, with the exact common arc parameter on both sides.
The geometric proof uses two marked triangle charts and the two
halves of a square, rather than a collar along the whole perimeter. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb AbstractSimplicialComplex Set
noncomputable section

abbrev ArcTime (k : ℕ) := ↥(Icc (0:ℝ) (k:ℝ))

def arcTimeInCycle (b k : ℕ) (hk : k<b+3) (t : ArcTime k) : CycleTime b :=
  ⟨t.val,t.property.1,t.property.2.trans (by exact_mod_cast hk.le)⟩

namespace DiskDomain
variable {b : ℕ} (D : DiskDomain b)

def initialArcParam (k : ℕ) (hk : k<b+3) (t : ArcTime k) : D.complex.Realization :=
  (D.domainRimHomeo (cycleParam b (arcTimeInCycle b k hk t))).val

theorem initialArcParam_injective (k : ℕ) (hk : k<b+3) :
    Function.Injective (D.initialArcParam k hk) := by
  intro s t h
  have he := D.domainRimHomeo.injective (Subtype.ext h)
  rcases (cycleParam_fibers b _ _).mp he with h|h|h
  · exact Subtype.ext (congrArg (fun s : CycleTime b => s.val) h)
  · have hle : (k:ℝ)<(b+3:ℕ) := by exact_mod_cast hk
    have he : t.val=(b+3:ℕ) := h.2
    linarith [t.property.2]
  · have hle : (k:ℝ)<(b+3:ℕ) := by exact_mod_cast hk
    have he : s.val=(b+3:ℕ) := h.2
    linarith [s.property.2]

theorem initialArcParam_range (k : ℕ) (hk : 0<k) (hk' : k<b+3) :
    Set.range (D.initialArcParam k hk') = {x | ∃ y∈initialArc b k, x=(D.domainRimHomeo y).val} := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨cycleParam b (arcTimeInCycle b k hk' t),
      (cycleParam_initialArc b k hk hk' _).mpr (Or.inl t.property.2),rfl⟩
  · rintro ⟨y,⟨i,hi,hs⟩,rfl⟩
    obtain ⟨r,hr0,hr1,s,hs',he⟩ := cycleParam_exists_segment b y i hs
    have h₁ : (i.val:ℝ)+1≤k := by exact_mod_cast hi
    let t : ArcTime k := ⟨s.val,s.property.1,by linarith⟩
    have ht : arcTimeInCycle b k hk' t=s := Subtype.ext rfl
    exact ⟨t,by rw [initialArcParam,ht,he]⟩

theorem diskArcTriangle_param (k : ℕ) (hk : 0<k) (hk' : k<b+3) (t : ArcTime k) :
    diskArcTriangle D k hk hk' (D.initialArcParam k hk' t)=
      (triangleRimHomeo (cycleParam 0 ⟨t.val/k,⟨div_nonneg t.property.1 (by positivity),
        (div_le_iff₀ (by exact_mod_cast hk)).2 (by norm_num; linarith [t.property.2,(Nat.cast_nonneg k : (0:ℝ)≤k)])⟩⟩)).val := by
  rw [initialArcParam,diskArcTriangle_rim,arcCycleHomeo_param]
  have he : arcTimeMap b k hk hk' (arcTimeInCycle b k hk' t) =
      ⟨t.val/k,⟨div_nonneg t.property.1 (by positivity),(div_le_iff₀ (by exact_mod_cast hk)).2
        (by norm_num; linarith [t.property.2,(Nat.cast_nonneg k : (0:ℝ)≤k)])⟩⟩ := by
    apply Subtype.ext
    change arcTime b k t.val=t.val/k
    rw [arcTime,ite_eq_left t.property.2]
  rw [he]

/-- The exact seam relation after taking both actual disk charts to
the two halves of the reference square. -/
theorem markedArc_half_eq {c : ℕ} (E : DiskDomain c) (k : ℕ) (hk : 0<k)
    (hkD : k<b+3) (hkE : k<c+3)
    (x : D.complex.Realization) (y : E.complex.Realization) :
    triangleUpper (diskArcTriangle D k hk hkD x)=triangleLower (diskArcTriangle E k hk hkE y) ↔
      ∃ t : ArcTime k, x=D.initialArcParam k hkD t ∧ y=E.initialArcParam k hkE t := by
  rw [triangleUpper_lower_eq]
  constructor
  · rintro ⟨he,hx⟩
    have hmem := (diskArcTriangle_seam D k hk hkD x).mp hx
    obtain ⟨t,ht⟩ := (show x∈Set.range (D.initialArcParam k hkD) from
      (D.initialArcParam_range k hk hkD).symm ▸ hmem)
    refine ⟨t,ht.symm,(diskArcTriangle E k hk hkE).injective ?_⟩
    rw [← he,← ht,D.diskArcTriangle_param,E.diskArcTriangle_param]
  · rintro ⟨t,rfl,rfl⟩
    constructor
    · rw [D.diskArcTriangle_param,E.diskArcTriangle_param]
    · exact (diskArcTriangle_seam D k hk hkD _).mpr ⟨_,(cycleParam_initialArc b k hk hkD _).mpr
        (Or.inl t.property.2),rfl⟩

end DiskDomain

/-- Two actual disks identify exactly one common marked boundary arc.
The result is homeomorphic to the closed disk. No planar gluing
theorem is assumed; the proof compares actual fibers to the two
halves of the square. -/
def glueAlongArcHomeo {b c : ℕ} (D : DiskDomain b) (E : DiskDomain c)
    (k : ℕ) (hk : 0<k) (hkD : k<b+3) (hkE : k<c+3)
    {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (f : D.complex.Realization → Y) (g : E.complex.Realization → Y)
    (hf : Continuous f) (hg : Continuous g) (hif : Function.Injective f) (hig : Function.Injective g)
    (hcover : ∀ y : Y, y∈Set.range f ∨ y∈Set.range g)
    (hseam : ∀ x y, f x=g y ↔ ∃ t : ArcTime k, x=D.initialArcParam k hkD t ∧ y=E.initialArcParam k hkE t) :
    Y ≃ₜ DiskBall := by
  let F := Sum.elim f g
  let f' := triangleUpper ∘ diskArcTriangle D k hk hkD
  let g' := triangleLower ∘ diskArcTriangle E k hk hkE
  let G := Sum.elim f' g'
  have hF : Continuous F := hf.sumElim hg
  have hG : Continuous G := (continuous_triangleUpper.comp (diskArcTriangle D k hk hkD).continuous).sumElim
    (continuous_triangleLower.comp (diskArcTriangle E k hk hkE).continuous)
  have hsF : Function.Surjective F := by
    intro y
    rcases hcover y with ⟨x,rfl⟩|⟨x,rfl⟩
    · exact ⟨Sum.inl x,rfl⟩
    · exact ⟨Sum.inr x,rfl⟩
  have hsG : Function.Surjective G := by
    intro y
    rcases triangle_cover y with ⟨x,rfl⟩|⟨x,rfl⟩
    · exact ⟨Sum.inl ((diskArcTriangle D k hk hkD).symm x),by simp [G,f']⟩
    · exact ⟨Sum.inr ((diskArcTriangle E k hk hkE).symm x),by simp [G,g']⟩
  have he (x y : D.complex.Realization ⊕ E.complex.Realization) : F x=F y ↔ G x=G y := by
    cases x <;> cases y
    all_goals simp only [F,G,Sum.elim_inl,Sum.elim_inr]
    · exact hif.eq_iff.trans (triangleUpper_injective.comp (diskArcTriangle D k hk hkD).injective).eq_iff.symm
    · exact (hseam _ _).trans (D.markedArc_half_eq E k hk hkD hkE _ _).symm
    · rw [eq_comm (a:=g _),eq_comm (a:=g' _)]
      exact (hseam _ _).trans (D.markedArc_half_eq E k hk hkD hkE _ _).symm
    · exact hig.eq_iff.trans (triangleLower_injective.comp (diskArcTriangle E k hk hkE).injective).eq_iff.symm
  exact homeoOfSameFibers F G hF hG hsF hsG he

end
end RandomThresholds.LocalGlobal
