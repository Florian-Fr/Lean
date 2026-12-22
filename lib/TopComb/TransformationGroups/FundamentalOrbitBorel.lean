module

public import TopComb.TransformationGroups.FundamentalOrbitLift

/-!
# A path description of the fundamental group of a Borel construction

Use Milnor's join as the contractible free factor. A path from `z` to `a • z`
projects to a loop after adjoining a path from a chosen vertex to its
translate. The contractible factor makes the latter choice immaterial.
-/

@[expose] public section

noncomputable section

open Topology TauCeti MulAction
open scoped unitInterval

universe u

namespace TopComb.OrbitLoops

open Path.Homotopic

local notation "Q" => Path.Homotopic.Quotient

variable {W Z : Type u} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  [TopologicalSpace Z] [MulAction W Z] [ContinuousSMul W Z]

/-- A vertex of the universal free space. -/
def vertex (W : Type u) [Group W] : MilnorJoin W :=
  ⟨fun n => if n = 0 then 1 else 0, by intro n; split <;> simp,
    (Set.finite_singleton 0).subset (by intro n hn; by_contra e; exact hn (ite_eq_right e)),
    hasSum_ite_eq 0 1, fun _ _ => 1⟩

omit [IsTopologicalGroup W] in
theorem contractible (W : Type u) [Group W] [TopologicalSpace W] :
    ContractibleSpace (MilnorJoin W) := by
  let : MulAction Unit W := MilnorJoin.trivialAction _ _
  refine (contractible_iff_id_nullhomotopic _).mpr ⟨vertex W, ?_⟩
  obtain ⟨H⟩ := MilnorJoin.equivariant_homotopy (K := Unit)
    (f := ContinuousMap.id (MilnorJoin W)) (g := ContinuousMap.const _ (vertex W))
    (fun _ _ => rfl) (fun _ _ => rfl)
  exact ⟨H.toHomotopy⟩

/-- A chosen based path of the contractible factor. -/
def joinPath (a : W) : Q (vertex W) (a • vertex W) := by
  have := contractible W
  exact Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _)

variable (W) in
/-- The Borel space in Milnor's join model. -/
abbrev Borel (Z : Type u) [MulAction W Z] := orbitRel.Quotient W (MilnorJoin W × Z)

variable (W) in
/-- The image of the chosen vertex and point. -/
def basepoint (z : Z) : Borel W Z := proj W (vertex W, z)

variable (z : Z)

/-- Supplement a path by the chosen path in the universal free space. -/
def pair (a : W) (p : Q z (a • z)) : Q (vertex W, z) (a • (vertex W, z)) :=
  prod (joinPath a) p

/-- Close up a path in the Borel space. -/
def close (a : W) (p : Q z (a • z)) : FundamentalGroup _ (basepoint W z) :=
  descend (proj_smul W a _) (pair z a p)

omit [IsTopologicalGroup W] [ContinuousSMul W Z] in
theorem pair_proj (a : W) (p : Q (vertex W, z) (a • (vertex W, z))) :
    pair z a (projRight p) = p := by
  have := contractible W
  have he : joinPath a = projLeft p := Subsingleton.elim _ _
  unfold pair
  rw [he]
  exact prod_projLeft_projRight p

/-- Every loop class has a representative of this form. -/
theorem close_surjective (α : FundamentalGroup _ (basepoint W z)) :
    ∃ (a : W) (p : Q z (a • z)), close z a p = α := by
  obtain ⟨u, hu, p, hp⟩ := lift_loop (W := W) (z := (vertex W,z))
    ContinuousMap.fst (fun _ _ => rfl) α
  obtain ⟨a, rfl⟩ := (show u ∈ orbit W (vertex W,z) from _root_.Quotient.exact hu)
  refine ⟨a, projRight p, ?_⟩
  unfold close
  rw [pair_proj]
  exact hp

private theorem projRight_trans {A : Type u} [TopologicalSpace A]
    {r s t : A × Z} (p : Q r s) (q : Q s t) :
    projRight (p.trans q) = (projRight p).trans (projRight q) := by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  exact congrArg Path.Homotopic.Quotient.mk (Path.map_trans _ _ _)

omit [TopologicalSpace W] [IsTopologicalGroup W] [ContinuousSMul W Z] in
theorem descend_append {a b : Z} {ha : proj W a = proj W z}
    {hb : proj W b = proj W z} (p : Q z a) (r : Path a b)
    (hr : ∀ t, proj W (r t) = proj W z) :
    descend hb (p.trans (Path.Homotopic.Quotient.mk r)) = descend ha p := by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  apply CategoryTheory.End.ext
  let d : Path (proj W z) (proj W z) := (p.map (proj W).continuous).cast rfl ha.symm
  have he : ((p.trans r).map (proj W).continuous).cast rfl hb.symm =
      d.trans (Path.refl (proj W z)) := by
    apply Path.ext
    funext t
    change proj W ((p.trans r) t) = _
    erw [Path.trans_apply, Path.trans_apply]
    split
    · rfl
    · exact hr _
  exact (congrArg Path.Homotopic.Quotient.mk he).trans
    (Path.Homotopic.Quotient.trans_refl (Path.Homotopic.Quotient.mk d))

/-- The change-of-endpoint relation for paths representing loops in the Borel space. -/
theorem close_eq {a b : W} (p : Q z (a • z)) (q : Q z (b • z)) :
    close z a p = close z b q ↔
      ∃ r : Path a b, p.trans (Path.Homotopic.Quotient.mk
        (r.map (continuous_id.smul (continuous_const (y := z))))) = q := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := descend_eq ContinuousMap.fst (fun _ _ => rfl)
      (pair z a p) (pair z b q) h
    refine ⟨r, ?_⟩
    have e := congrArg projRight hr
    rw [projRight_trans, pair, pair, projRight_prod, projRight_prod] at e
    exact e
  · rintro ⟨r, rfl⟩
    let t := r.map (continuous_id.smul (continuous_const (y := (vertex W,z))))
    let v := (pair z a p).trans (Path.Homotopic.Quotient.mk t)
    have he : projRight v = p.trans (Path.Homotopic.Quotient.mk
        (r.map (continuous_id.smul (continuous_const (y := z))))) := by
      unfold v
      rw [projRight_trans, pair, projRight_prod]
      rfl
    unfold close
    rw [← he, pair_proj]
    exact (descend_append (vertex W,z) (pair z a p) t (fun s => proj_smul W (r s) _)).symm


/-- Translate an endpoint path along the group action. -/
def translate (a b : W) (q : Q z (b • z)) : Q (a • z) ((a*b) • z) :=
  (q.map (⟨(a • ·), continuous_const.smul continuous_id⟩ : C(Z,Z))).cast rfl (mul_smul a b z)

omit [IsTopologicalGroup W] in
theorem descend_mul (a b : W) (p : Q z (a • z)) (q : Q z (b • z)) :
    descend (proj_smul W (a*b) z) (p.trans (translate z a b q)) =
      descend (proj_smul W b z) q * descend (proj_smul W a z) p := by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  let r : Path (a • z) ((a*b) • z) :=
    (q.map ((continuous_const (y := a)).smul continuous_id)).cast rfl (mul_smul a b z)
  let u : Path (proj W z) (proj W z) := (p.map (proj W).continuous).cast rfl
    (proj_smul W a z).symm
  let v : Path (proj W z) (proj W z) := (q.map (proj W).continuous).cast rfl
    (proj_smul W b z).symm
  have he : ((p.trans r).map (proj W).continuous).cast rfl (proj_smul W (a*b) z).symm =
      u.trans v := by
    apply Path.ext
    funext t
    change proj W ((p.trans r) t) = _
    erw [Path.trans_apply, Path.trans_apply]
    split
    · rfl
    · exact proj_smul W a _
  exact CategoryTheory.End.ext (congrArg Path.Homotopic.Quotient.mk he)

/-- Multiplication of Borel loops corresponds to concatenation after translation.
The fundamental group uses categorical composition as its multiplication. -/
theorem close_mul (a b : W) (p : Q z (a • z)) (q : Q z (b • z)) :
    close z (a*b) (p.trans (translate z a b q)) = close z b q * close z a p := by
  let v := (pair z a p).trans (translate (vertex W,z) a b (pair z b q))
  have he : projRight v = p.trans (translate z a b q) := by
    unfold v
    rw [projRight_trans, pair, projRight_prod]
    congr 1
    obtain ⟨d, hd⟩ := Path.Homotopic.Quotient.mk_surjective (joinPath b)
    obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    unfold pair
    rw [← hd]
    rfl
  unfold close
  rw [← he, pair_proj]
  exact descend_mul (vertex W, z) a b (pair z a p) (pair z b q)

end TopComb.OrbitLoops
