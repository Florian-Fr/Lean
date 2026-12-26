module

public import TopComb.SphereGraphs.BorderedEnds
public import TopComb.SphereGraphs.CornerCount
public import TopComb.SphereGraphs.RadialDrawing
public import TopComb.SphereGraphs.Sectors

/-!
# The corners of a drawing with straight radii

Let `C` be a radial cut of a drawing of a finite multigraph in the plane
(`TopComb.GraphDrawing.RadialCut`), so that near every vertex the new drawing consists of radii. The
darts at a vertex `v` are the pairs of an edge and one of its two ends at `v`. They have directions
`C.angle`, and so a cyclic order.

* `TopComb.GraphDrawing.RadialCut.exists_card_lt_four`: if the edges are two-coloured, and every
  region is bordered by at least three edges as soon as there are two regions, then at some
  vertex fewer than four darts have a colour different from the colour of the next dart.
-/

@[expose] public section

open Set Topology unitInterval AffineMap TopComb.SphereGraphs

noncomputable section

namespace TopComb

universe u v

variable {V : Type u} {E : Type v} {ends : E → Sym2 V}

namespace GraphDrawing.RadialCut

variable {D : GraphDrawing ends ℂ} (C : RadialCut D)

variable (D) in
/-- The vertex of a dart. -/
def vertex (d : E × Bool) : V := (exists_vertex (D := D) d.1 d.2).choose

theorem arc_endParam (d : E × Bool) : D.arc d.1 (endParam d.2) = D.point (vertex D d) :=
  (exists_vertex (D := D) d.1 d.2).choose_spec

theorem vertex_eq {d : E × Bool} {v : V} (h : D.arc d.1 (endParam d.2) = D.point v) :
    vertex D d = v :=
  D.point_injective ((arc_endParam d).symm.trans h)

variable (D) in
/-- The darts at a vertex. -/
abbrev Dart (v : V) : Type v := {d : E × Bool // vertex D d = v}

/-- The angle of the radius of a dart. -/
def angle (d : E × Bool) : ℝ := (D.arc d.1 (C.cut d.1 d.2) - D.point (vertex D d)).arg

/-- The angles of the darts at a vertex. -/
def angleAt (v : V) (i : Dart D v) : ℝ := C.angle i.1

theorem radius_eq (d : E × Bool) (s : ℝ) : C.radius d.1 d.2 s =
    D.point (vertex D d) + (s * C.r (vertex D d) : ℝ) * Complex.exp (C.angle d * Complex.I) := by
  have h1 : ‖D.arc d.1 (C.cut d.1 d.2) - D.point (vertex D d)‖ = C.r (vertex D d) := by
    rw [← dist_eq_norm, C.dist_cut d.1 d.2 _ (arc_endParam d)]
  rw [radius, arc_endParam, lineMap_apply_module', angle, ← h1, Complex.ofReal_mul, mul_assoc,
    Complex.norm_mul_exp_arg_mul_I, Complex.real_smul, add_comm]

theorem arc_cut_eq (d : E × Bool) : D.arc d.1 (C.cut d.1 d.2) =
    D.point (vertex D d) + C.r (vertex D d) * Complex.exp (C.angle d * Complex.I) := by
  have h := C.radius_eq d 1
  rwa [radius, lineMap_apply_one, one_mul] at h

theorem ray_eq (d : E × Bool) :
    ray (D.point (vertex D d)) (C.r (vertex D d)) (C.angle d) = C.radius d.1 d.2 '' Ioo 0 1 := by
  have h := C.r_pos (vertex D d)
  ext y
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s / C.r (vertex D d), ⟨div_pos hs.1 h, (div_lt_one h).2 hs.2⟩, ?_⟩
    rw [radius_eq, div_mul_cancel₀ _ h.ne']
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s * C.r (vertex D d), ⟨mul_pos hs.1 h, by nlinarith [hs.2]⟩, (C.radius_eq d s).symm⟩

theorem ray_angleAt {v : V} (i : Dart D v) :
    ray (D.point v) (C.r v) (C.angleAt v i) = C.radius i.1.1 i.1.2 '' Ioo 0 1 := by
  obtain ⟨d, rfl⟩ := i
  exact C.ray_eq d

/-- Different darts at a vertex have different directions. -/
theorem eq_of_isAngle (v : V) (i j : Dart D v)
    (h : IsAngle (C.angleAt v) i (C.angleAt v j)) : i = j := by
  obtain ⟨d, hd⟩ := i
  obtain ⟨d', rfl⟩ := j
  obtain ⟨k, hk⟩ := h
  have h1 : C.radius d.1 d.2 1 = C.radius d'.1 d'.2 1 := by
    rw [radius_eq, radius_eq, hd]
    congr 2
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-k, ?_⟩
    change C.angle d' = C.angle d + k * (2 * Real.pi) at hk
    rw [hk]
    push_cast
    ring
  obtain ⟨h2, h3, -⟩ := C.radius_injective ⟨one_pos, le_rfl⟩ ⟨one_pos, le_rfl⟩ h1
  exact Subtype.ext (Prod.ext h2 h3)

variable [Finite E]

/-- The next dart at the same vertex. -/
def succFun (d : E × Bool) : E × Bool := (next (C.angleAt (vertex D d)) ⟨d, rfl⟩).1

theorem succFun_eq {v : V} (i : Dart D v) : C.succFun i.1 = (next (C.angleAt v) i).1 := by
  obtain ⟨d, rfl⟩ := i
  rfl

theorem vertex_succFun (d : E × Bool) : vertex D (C.succFun d) = vertex D d :=
  (next (C.angleAt (vertex D d)) ⟨d, rfl⟩).2

theorem succFun_injective : Function.Injective C.succFun := by
  intro d d' h
  have h1 : vertex D d' = vertex D d := by rw [← C.vertex_succFun d', ← h, C.vertex_succFun]
  have h2 : next (C.angleAt (vertex D d)) ⟨d, rfl⟩ = next (C.angleAt (vertex D d)) ⟨d', h1⟩ :=
    Subtype.ext (h.trans (C.succFun_eq ⟨d', h1⟩))
  exact congrArg Subtype.val (next_injective (C.eq_of_isAngle _) h2)

/-- The permutation of the darts that maps every dart to the next dart at the same vertex. -/
def succ : Equiv.Perm (E × Bool) :=
  Equiv.ofBijective C.succFun (Finite.injective_iff_bijective.1 C.succFun_injective)

/-- The sector between a dart and the next dart. -/
def corner (d : E × Bool) : Set ℂ :=
  sector (D.point (vertex D d)) (C.r (vertex D d)) (C.angle d)
    (nextAngle (C.angleAt (vertex D d)) ⟨d, rfl⟩)

theorem corner_nonempty (d : E × Bool) : (C.corner d).Nonempty :=
  sector_nonempty (C.r_pos _) (lt_nextAngle (C.angleAt (vertex D d)) ⟨d, rfl⟩)

theorem disjoint_corner_support (d : E × Bool) :
    Disjoint (C.corner d) (C.drawing.support univ) := by
  refine disjoint_sector (θ := C.angleAt (vertex D d)) (C.r_pos _) (fun y hy hyd => ?_) ⟨d, rfl⟩
  rcases C.eq_or_exists_of_mem_support hy hyd with h | ⟨e, b, hv, s, hs, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨⟨(e, b), vertex_eq (d := (e, b)) hv⟩,
      (C.ray_angleAt _).ge (mem_image_of_mem _ hs)⟩

theorem exists_region (d : E × Bool) : ∃ F ∈ C.drawing.regions univ, C.corner d ⊆ F :=
  exists_components_superset (C.corner_nonempty d) isPreconnected_sector
    (subset_compl_iff_disjoint_right.2 (C.disjoint_corner_support d))

/-- The region of the corner of a dart. -/
def left (d : E × Bool) : C.drawing.regions univ :=
  ⟨(C.exists_region d).choose, (C.exists_region d).choose_spec.1⟩

theorem corner_subset_left (d : E × Bool) : C.corner d ⊆ C.left d :=
  (C.exists_region d).choose_spec.2

theorem left_eq {d : E × Bool} {F : C.drawing.regions univ} (h : (F.1 ∩ C.corner d).Nonempty) :
    C.left d = F := by
  obtain ⟨y, hy, hy'⟩ := h
  exact Subtype.ext (eq_of_mem_components (C.left d).2 F.2 ⟨y, C.corner_subset_left d hy', hy⟩)

omit [Finite E] in
theorem borders_of_ray_subset {d : E × Bool} {F : Set ℂ}
    (h : ray (D.point (vertex D d)) (C.r (vertex D d)) (C.angle d) ⊆ closure F) :
    C.drawing.Borders d.1 F := by
  have h1 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  exact ⟨_, C.radius_mem_interior d.1 d.2 h1, h ((C.ray_eq d).ge (mem_image_of_mem _ h1))⟩

theorem borders_left (d : E × Bool) : C.drawing.Borders d.1 (C.left d) ∧
    C.drawing.Borders (C.succ d).1 (C.left d) := by
  constructor
  · refine C.borders_of_ray_subset (Subset.trans ?_ (closure_mono (C.corner_subset_left d)))
    exact ray_subset_closure_sector (θ := C.angleAt (vertex D d)) (C.r_pos _) ⟨d, rfl⟩
  · refine C.borders_of_ray_subset (Subset.trans ?_ (closure_mono (C.corner_subset_left d)))
    have h := ray_next_subset_closure_sector (p := D.point (vertex D d))
      (θ := C.angleAt (vertex D d)) (C.r_pos (vertex D d)) ⟨d, rfl⟩
    change ray _ _ (C.angle (C.succFun d)) ⊆ _ at h
    change ray (D.point (vertex D (C.succFun d))) (C.r (vertex D (C.succFun d))) _ ⊆ _
    rwa [C.vertex_succFun]

theorem corner_eq {v : V} (i : Dart D v) : C.corner i.1 =
    sector (D.point v) (C.r v) (C.angleAt v i) (nextAngle (C.angleAt v) i) := by
  obtain ⟨d, rfl⟩ := i
  rfl

/-- A region that borders the edge of a dart is the region of the corner after or before the dart.
-/ theorem left_eq_or_of_borders [Finite V] {d : E × Bool} {F : C.drawing.regions univ}
    (h : C.drawing.Borders d.1 F) : C.left d = F ∨ C.left (C.succ.symm d) = F := by
  obtain ⟨d, rfl⟩ := C.succ.surjective d
  rw [Equiv.symm_apply_apply]
  have h1 : (C.drawing.arc (C.succ d).1 '' C.endPart (C.succ d).1 (C.succ d).2 ∩
      closure F.1).Nonempty := by
    rw [endPart]
    split_ifs
    · exact (closure_inter_arc_nonempty F.2 h (C.cut_mem _ true)).2
    · exact (closure_inter_arc_nonempty F.2 h (C.cut_mem _ false)).1
  obtain ⟨x, hx, hxF⟩ := h1
  obtain ⟨s, hs, rfl⟩ := C.exists_radius_of_mem_image hx
  let i : Dart D (vertex D d) := ⟨d, rfl⟩
  have h2 : C.succ d = (next (C.angleAt (vertex D d)) i).1 := rfl
  have h3 := (C.ray_eq (C.succ d)).ge (mem_image_of_mem _ hs)
  have h5 : vertex D (C.succ d) = vertex D d := C.vertex_succFun d
  rw [h5] at h3
  have h4 := exists_sector_of_mem_closure (θ := C.angleAt (vertex D d)) (C.r_pos (vertex D d))
    (K := C.drawing.support univ) (fun j => ?_)
    (subset_compl_iff_disjoint_right.1 (subset_of_mem_components F.2)) i h3 hxF
  · rw [← C.corner_eq, ← C.corner_eq] at h4
    exact h4.imp C.left_eq C.left_eq
  · refine (C.ray_angleAt j).le.trans ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [support_eq]
    exact Or.inr (mem_biUnion (mem_univ _) (C.radius_mem_interior _ _ hs))

open Finset in
/-- **A vertex with fewer than four colour changes.** Let the edges of a finite multigraph with at
least one vertex, drawn in the plane, be two-coloured. If every region is bordered by at least three
edges, as soon as there are two regions, then at some vertex fewer than four darts have a colour
different from the colour of the next dart. -/
theorem exists_card_lt_four [Finite V] [Nonempty V] [∀ v, Fintype (Dart D v)]
    (h3 : 2 ≤ (C.drawing.regions univ).ncard →
      ∀ F ∈ C.drawing.regions univ, 3 ≤ {e | C.drawing.Borders e F}.ncard) (c : E → Bool) :
    ∃ v, #{i : Dart D v | c i.1.1 ≠ c (next (C.angleAt v) i).1.1} < 4 := by
  classical
  by_contra! h
  have := Fintype.ofFinite V
  have := Fintype.ofFinite E
  have hS : (univ : Set E).Finite := toFinite _
  obtain ⟨hfin, heuler⟩ := C.drawing.ncard_regions (Homeomorph.refl ℂ) hS
  have := hfin.fintype
  have h5 : ∀ v, 4 ≤ #{d : E × Bool | vertex D d = v ∧ c d.1 ≠ c (C.succ d).1} := fun v => by
    refine (h v).trans (card_le_card_of_injOn Subtype.val (fun i hi => ?_)
      Subtype.val_injective.injOn)
    have h6 : (C.succ i.1).1 = (next (C.angleAt v) i).1.1 := congrArg Prod.fst (C.succFun_eq i)
    simp only [coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hi ⊢
    exact ⟨i.2, h6 ▸ hi⟩
  have h1 : ∀ e : E, #{d : E × Bool | d.1 = e} = 2 := fun e => by
    have : ({d : E × Bool | d.1 = e} : Finset (E × Bool)) = {(e, false), (e, true)} := by
      ext ⟨e', b⟩
      cases b <;> simp
    rw [this, card_pair (by simp)]
  have h6 : 4 * Fintype.card V ≤ 2 * Fintype.card E := by
    have h7 : ∑ v, #{d : E × Bool | vertex D d = v} = Fintype.card (E × Bool) :=
      (card_eq_sum_card_fiberwise (f := vertex D) (t := Finset.univ)
        fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)).symm
    have h8 := sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset V)) => (h5 v).trans
      (card_le_card (t := {d : E × Bool | vertex D d = v}) fun d hd => by
        simp only [mem_filter, Finset.mem_univ, true_and] at hd ⊢
        exact hd.1)
    rw [h7, sum_const, Nat.nsmul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_bool] at h8
    lia
  have hV : 0 < Fintype.card V := Fintype.card_pos
  rw [ncard_univ, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at heuler
  have h7 := h3 (by lia)
  have h8 := card_add_card_le_of_corners (vertex D) Prod.fst C.succ C.left
    (fun e F => C.drawing.Borders e F.1) c h1 C.borders_left (fun d F => C.left_eq_or_of_borders)
    (fun F => by
      have := h7 F.1 F.2
      rwa [ncard_eq_toFinset_card', toFinset_ofPred] at this) h5
  rw [← Nat.card_eq_fintype_card (α := C.drawing.regions univ), Nat.card_coe_set_eq] at h8
  lia

end GraphDrawing.RadialCut

end TopComb
