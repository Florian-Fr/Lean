module

public import TopComb.MW.LML.FixedAngularModel
public import TopComb.MW.LML.FixedSheet

@[expose] public section

/-!
# Nested angular cuts of a wide ribbon

The equator at an interior last-coordinate value inherits the original disk
factor and radius. Iterating this operation records precisely the ambient ball
cuts that recognize a fixed-sheet box, down to the split between two poles.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti TopComb.MW.LML

local notation "V" => fun n : ℕ => Fin n → ℝ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {a k q : ℕ} {r t : ℝ} {B : Set E} {ψ : E → ℝ} {f : V ((k+1)+1) × V q → E}

/-- Insert the actual regular value, keeping the entire transverse disk parameter. -/
def equatorialParameter (k q : ℕ) (t : ℝ) (z : V (k+1) × V q) : V ((k+1)+1) × V q := (Fin.snoc z.1 t,z.2)

theorem equatorialParameter_maps (ht : t ∈ Ioo (-1) 1) :
    MapsTo (equatorialParameter k q t) (ribbonDomain k q r) (ribbonDomain (k+1) q r) :=
  fun _ hz => ⟨(snoc_angular_rim ht).2 hz.1,hz.2⟩

private theorem equatorialParameter_pl : TauCeti.IsPLOn (equatorialParameter k q t) univ := by
  let p := (ContinuousLinearMap.fst ℝ (V (k+1)) (V q)).toContinuousAffineMap
  let v := (ContinuousLinearMap.snd ℝ (V (k+1)) (V q)).toContinuousAffineMap
  exact isPLOn_continuousAffineMap (((snocL (k+1)).comp (p.prod (ContinuousAffineMap.const ℝ _ t))).prod v) _

omit [FiniteDimensional ℝ E] in
/-- Restricting the given ribbon parametrization produces a proper ribbon in the
actual wall, with the original radius and the same disk boundary. -/
theorem IsProperRibbon.on_angularWall (hf : IsProperRibbon (k+1) q (a+2) r B f)
    (ht : t ∈ Ioo (-1) 1) (G : LevelCutGeometry (a+1) B ψ t)
    (height : ∀ z ∈ ribbonDomain (k+1) q r, ψ (f z) = angularHeight (k+1) z.1) :
    IsProperRibbon k q (a+1) r (cutLevel B ψ t) (f ∘ equatorialParameter k q t) := by
  have m := equatorialParameter_maps (k := k) (q := q) (r := r) ht
  have level (z) (hz : z ∈ ribbonDomain k q r) : ψ (f (equatorialParameter k q t z)) = t := by
    rw [height _ (m hz)]
    change (Fin.snoc z.1 t : V ((k+1)+1)) (Fin.last (k+1)) = t
    simp
  have maps : MapsTo (f ∘ equatorialParameter k q t) (ribbonDomain k q r) (cutLevel B ψ t) :=
    fun z hz => ⟨hf.mapsTo (m hz), level z hz⟩
  have hpl := hf.pl.isPLOn.comp (equatorialParameter_pl.mono (subset_univ _)) m
  refine ⟨hpl.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
    ((isCompact_sphere _ _).prod (isCompact_closedBall _ _)), ?_, maps, ?_⟩
  · intro x hx y hy h
    have e := hf.inj (m hx) (m hy) h
    refine Prod.ext ?_ (congrArg (fun z : V ((k+1)+1) × V q => z.2) e)
    simpa only [equatorialParameter,Fin.init_snoc] using congrArg (fun z : V ((k+1)+1) × V q => Fin.init z.1) e
  · intro x hx
    exact (G.face_boundary _ (maps hx)).trans (hf.boundary _ (m hx))

/-- Nested ambient cuts of a specified ribbon. At each stage the height agrees
with the next angular coordinate on the ribbon. The last wall separates the
negative pole from the positive pole. -/
inductive AngularCutTower {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (q : ℕ) (r : ℝ) :
    (k n : ℕ) → Set E → (V (k+1) × V q → E) → Prop where
  | zero {a : ℕ} {B : Set E} {f : V 1 × V q → E} (ψ : E → ℝ) (t : ℝ) (ht : t ∈ Ioo (-1) 1)
      (geometry : LevelCutGeometry a B ψ t)
      (height : ∀ z ∈ ribbonDomain 0 q r, ψ (f z) = angularHeight 0 z.1) :
      AngularCutTower q r 0 (a+1) B f
  | succ {k a : ℕ} {B : Set E} {f : V ((k+1)+1) × V q → E} (ψ : E → ℝ) (t : ℝ) (ht : t ∈ Ioo (-1) 1)
      (geometry : LevelCutGeometry (a+1) B ψ t)
      (height : ∀ z ∈ ribbonDomain (k+1) q r, ψ (f z) = angularHeight (k+1) z.1)
      (lower : AngularCutTower q r k (a+1) (cutLevel B ψ t) (f ∘ equatorialParameter k q t)) :
      AngularCutTower q r (k+1) (a+2) B f

end TopComb.MW.LinearFrame.LML
