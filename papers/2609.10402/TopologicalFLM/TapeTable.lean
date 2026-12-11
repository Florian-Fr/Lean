module

public import TopologicalFLM.TapePools

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine
open TopComb

variable {F : Type} [Wire F] (t : LinearKit F)
abbrev Constants (F : Type) := List (List (List (List (List F))))
def coefficients (g : DataBoard F) (a b : ℕ) (v w : Col F) :=
  List.ofFn ((t.ops g.1).entry g.2.grid a b v w)
/-- Indexed in order by degrees a,b, basis positions i,j, then
coordinates in the chosen basis in degree a+b. The zero-dimensional
target uses the empty list of coordinates. -/
def constants (g : DataBoard F) : Constants F :=
  matrix g.2.d fun a b => (fetch g.2 1 a).map fun x => (fetch g.2 1 b).map fun y => coefficients t g a b x y

theorem coeff_poly : Poly (fun x : Factors (DataBoard F) F =>
    coefficients t x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 x.2) := by
  have hg : Poly (fun x : Factors (DataBoard F) F => x.1.1.1.1) := left.fst.fst.fst
  have ha : Poly (fun x : Factors (DataBoard F) F => x.1.1.1.2) := left.fst.fst.snd
  have hb : Poly (fun x : Factors (DataBoard F) F => x.1.1.2) := left.fst.snd
  exact solve_poly t hg.fst (ha.plus hb) (hg.snd.fetch (fixed 1) (ha.plus hb))
    (prod_poly t hg.fst ha hb left.snd right)

theorem constants_poly : Poly (constants t) := by
  have hg : Poly (fun x : Indices (DataBoard F) => x.1.1.2) := left.fst.snd
  exact right.dim.matrix ((hg.fetch (fixed 1) left.snd).map (((hg.fetch (fixed 1) right).comp left).map (coeff_poly t)))

/-- Includes the ambient coordinate data, all basis columns, structure
constants and cup-length. The subalgebra basis is row one. -/
abbrev Output (F : Type) := DataBoard F × Constants F × ℕ
def packOut (g : DataBoard F) : Output F := (g,constants t g,Ops.lengthOut g.2.grid)
theorem out_poly : Poly (packOut t) := ident.pair ((constants_poly t).pair (length_poly.comp right))
end TopologicalFLM.Algorithms.TapeMachine
