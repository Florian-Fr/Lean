module

public import TopologicalFLM.FaceAlgebraKit

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
open TopComb
open FieldMatrix Module
variable {F A : Type} [Field F] [DecidableEq F] [DecidableEq A]
variable (fs : List (List A))

abbrev Hspace (F : Type) [Field F] (fs : List (List A)) (d : ℕ) := (Z F fs d).map (B F fs d).mkQ

def classOf (d : ℕ) (v : Vec F (faceWidth fs d)) (hv : v ∈ Z F fs d) : Hspace F fs d :=
  ⟨(B F fs d).mkQ v,Submodule.mem_map_of_mem hv⟩

theorem span_basis_eq (d : ℕ) :
    Submodule.span F (Set.range (qcol (faceWidth fs d) (incoming (F := F) (lower fs d) (level fs d)) (basisFaces (F := F) fs d))) =
      Hspace F fs d := (qspan_range ..).symm.trans (basisFaces_spec fs d).1

def coordinatesEquiv (d : ℕ) : Vec F (rank F fs d) ≃ₗ[F] Hspace F fs d :=
  (Basis.span (basisFaces_spec (F := F) fs d).2).equivFun.symm.trans (LinearEquiv.ofEq _ _ (span_basis_eq fs d))

theorem coordinates_value (d : ℕ) (v : Vec F (rank F fs d)) :
    (coordinatesEquiv fs d v).val = (B F fs d).mkQ (combine _ (basisFaces fs d) v) := by
  let b := Basis.span (basisFaces_spec (F := F) fs d).2
  change (b.equivFun.symm v).val = _
  rw [Basis.equivFun_symm_apply]
  simp only [b,combine,map_sum,map_smul,Submodule.coe_sum,Submodule.coe_smul_of_tower,Basis.coe_span_apply]
  rfl


theorem representative_cycle (d : ℕ) (v : List F) : read _ (representative fs d v) ∈ Z F fs d := by
  rw [representative,read_expand]
  exact (reps_cycles ..) ((mem_space ..).mpr ⟨_,rfl⟩)

theorem coordinates_class (d : ℕ) (v : List F) :
    coordinatesEquiv fs d (read _ v) = classOf fs d _ (representative_cycle fs d v) := by
  apply Subtype.ext
  rw [coordinates_value]
  exact congrArg (B F fs d).mkQ (read_expand _ _ _).symm

omit [DecidableEq F] in
theorem constant_closed (h : Presentation fs) :
    wordVec fs 0 (fun _ => (1:F)) ∈ Z F fs 0 := by
  apply closed_write h;intro w hw
  obtain ⟨_,hl⟩ := mem_level.mp hw
  obtain _|⟨x,w⟩ := w
  · simp at hl
  obtain _|⟨y,w⟩ := w
  · simp at hl
  have : w=[] := by simpa using hl
  subst w;simp [delta_cons]

theorem coordinates_one (h : Presentation fs) :
    coordinatesEquiv fs 0 (read _ (unitCoords F fs)) =
      classOf fs 0 _ (constant_closed (F := F) fs h) := by
  apply Subtype.ext
  rw [coordinates_value]
  apply qcoords_correct
  rw [(basisFaces_spec ..).1]
  exact Submodule.mem_map_of_mem (constant_closed fs h)

theorem coordinates_product (h : Presentation fs) (a b : ℕ) (v w : List F) :
    coordinatesEquiv fs (a+b) (read _ ((faceOps F fs).times a b v w)) =
      classOf fs (a+b) _ (cupVector_closed h a b _ _ (representative_cycle fs a v) (representative_cycle fs b w)) := by
  apply Subtype.ext
  rw [coordinates_value]
  exact productCoords_correct h a b _ _ (representative_cycle fs a v) (representative_cycle fs b w)

/-- A degreewise isomorphism from the finite face cohomology to a target algebra,
taking the constant class and the front/back product to the target's unit and product. -/
structure Comparison (T : Table F) (h : Presentation fs) where
  equiv : ∀ d, Hspace F fs d ≃ₗ[F] T.M d
  unit : equiv 0 (classOf fs 0 _ (constant_closed fs h)) = T.one
  product : ∀ a b (v w : List F) (hv : read _ v ∈ Z F fs a) (hw : read _ w ∈ Z F fs b),
    equiv (a+b) (classOf fs (a+b) _ (cupVector_closed h a b v w hv hw)) =
      T.mul (a+b) a b (equiv a (classOf fs a _ hv)) (equiv b (classOf fs b _ hw))

omit [DecidableEq F] in
theorem mapped_space {M : Type} [AddCommGroup M] [Module F M] {d : ℕ}
    (L : Vec F d ≃ₗ[F] M) (s : Columns F) :
    Submodule.span F {y | ∃ v ∈ s, L (read d v) = y} = (space d s).map L.toLinearMap := by
  rw [space_range,Submodule.map_span,← Set.range_comp]
  congr 1;ext x
  constructor
  · rintro ⟨v,hv,rfl⟩;obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hv;exact ⟨j,rfl⟩
  rintro ⟨j,rfl⟩;exact ⟨_,List.get_mem ..,rfl⟩

theorem select_absolute (d : ℕ) (s : Columns F) :
    space d (select d [] s) = space d s ∧ LinearIndependent F (column d (select d [] s)) := by
  obtain ⟨he,hf⟩ := select_spec d ([] : Columns F) s
  have eq := congrArg (Submodule.comap (space d ([] : Columns F)).mkQ) he
  simp only [qspan,Submodule.comap_map_mkQ,space_nil,bot_sup_eq] at eq
  exact ⟨eq,hf.of_comp (space d ([] : Columns F)).mkQ⟩

def readsOfComparison {T : Table F} {h : Presentation fs} (c : Comparison fs T h) (D : ℕ) : Reads T (faceOps F fs) D := by
  let L := fun d => (coordinatesEquiv fs d).trans (c.equiv d)
  let v := fun d (x : List F) => L d (read _ x)
  have span (d : ℕ) (s : Columns F) : sp v d s = (space (rank F fs d) s).map (L d).toLinearMap :=
    mapped_space (L d) s
  refine { v := v, unit := ?_, atoms := ?_, multiply := ?_, preserve := ?_, free := ?_, solve := ?_ }
  · exact (congrArg (c.equiv 0) (coordinates_one fs h)).trans c.unit
  · intro d _;rw [span];change (space _ (units F _)).map _ = ⊤
    rw [units_space,Submodule.map_top,LinearEquiv.range]
  · rintro d a b rfl _ x y
    apply (congrArg (c.equiv _) (coordinates_product fs h a b x y)).trans
    apply (c.product a b _ _ (representative_cycle fs a x) (representative_cycle fs b y)).trans
    simp only [v,L,LinearEquiv.trans_apply,coordinates_class]
  · intro d _ s;rw [span,span]
    exact congrArg _ (select_absolute _ s).1
  · intro d _ s
    exact (select_absolute (rank F fs d) s).2.map' (L d).toLinearMap (L d).ker
  intro d _ s z hm
  rw [span] at hm
  obtain ⟨w,hw,he⟩ := hm
  have eq : w = read _ z := (L d).injective he
  have hy := coords_correct (rank F fs d) s z ((member_iff ..).mpr (eq ▸ hw))
  simpa only [combine,map_sum,map_smul,faceOps,column,v] using congrArg (L d) hy

end TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
