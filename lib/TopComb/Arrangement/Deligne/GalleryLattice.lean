module

public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.GroupTheory.Torsion
public import TopComb.Arrangement.Deligne.Groupoid

/-!
# The lattice of positive galleries, and torsion freeness

Let `R` be a set with a metric with values in `ℕ` that has local joins and an antipodal map, for
example the set of the regions of a simplicial arrangement of hyperplanes. The classes of positive
galleries with the starting point `A` are ordered by the relation that `h` begins with `f`. This
order is a lattice. The points `X` with the order that `X` lies between `A` and `Y` are an interval
of it, the interval between the identity and the half turn; so they form a lattice with least
element `A` and greatest element `opp A`. For the regions of a simplicial arrangement this is a
theorem of A. Björner, P. Edelman and G. M. Ziegler.

The morphisms of the groupoid of galleries that start in `A`, ordered by the relation that
`f⁻¹ h` is positive, are a lattice as well. The vertex group at `A` acts on this lattice, freely.
Hence the group has no elements of finite order: the meet of the finitely many powers of such an
element is fixed by it.

## Main definitions

* `Gallery.PosFrom A`: the classes of the positive galleries with the starting point `A`;
* `Gallery.GalFrom A`: the morphisms of the groupoid of galleries with the starting point `A`;
* `Gallery.BasedAt A`: the points with the order `X ≤ Y` if `X` lies between `A` and `Y`.

## Main results

* `Gallery.reverse`: the functor that reverses positive galleries;
* `Gallery.PosFrom.exists_isGLB`: **every nonempty set of classes of positive galleries with a
  common starting point has a greatest common beginning**;
* `Gallery.PosFrom.instLattice`, `Gallery.GalFrom.instLattice`: the orders are lattices;
* `Gallery.BasedAt.instLattice`: **the points form a lattice**;
* `Gallery.eq_one_of_pow_eq_one`: **the vertex groups of the groupoid of galleries are torsion
  free.**

## References

* P. Deligne, *Les immeubles des groupes de tresses généralisés*, Invent. Math. 17 (1972), 273–302.
* A. Björner, P. Edelman, G. M. Ziegler, *Hyperplane arrangements with a lattice of regions*,
  Discrete Comput. Geom. 5 (1990), 263–288.
* P. Dehornoy, *Gaussian groups are torsion free*, J. Algebra 210 (1998), 291–297.
-/

@[expose] public section

open CategoryTheory

namespace TopComb.Gallery

variable {R : Type*} [GalleryMetric R] {A B C D E X Y Z : R}

/-! ### Reversal of galleries -/

/-- The functor that reverses galleries. -/
noncomputable def pathReverse (R : Type*) [GalleryMetric R] :
    Paths (Graph R) ⥤ (Positive R)ᵒᵖ :=
  Paths.lift (V := Graph R)
    { obj := fun (C : Graph R) => Opposite.op (pt (R := R) C)
      map := fun {C D : Graph R} _ => (geod (R := R) D C).op }

/-- The reversal of a gallery. -/
noncomputable def pathRev {C D : R} (p : Quiver.Path (V := Graph R) C D) : pt D ⟶ pt C :=
  (@CategoryTheory.Functor.map (Paths (Graph R)) _ (Positive R)ᵒᵖ _ (pathReverse R) C D p).unop

theorem weight_pathRev {C D : R} (p : Quiver.Path (V := Graph R) C D) :
    weight (pathRev p) = pathWeight p := by
  induction p with
  | nil => rfl
  | @cons D E p e ih =>
    have h1 : ∀ {D E : R} (p : Quiver.Path (V := Graph R) C D),
        weight (pathRev p) = pathWeight p →
          weight (geod E D ≫ pathRev p) = pathWeight p + d D E := by
      intro D E p h
      rw [weight_comp, h, weight_geod, d_comm, add_comm]
    exact h1 p ih

/-- **The functor that reverses positive galleries.** -/
noncomputable def reverse (R : Type*) [GalleryMetric R] : Positive R ⥤ (Positive R)ᵒᵖ :=
  CategoryTheory.Quotient.lift _ (pathReverse R) fun C D p q h =>
    congrArg Quiver.Hom.op ((eq_geod_iff (C := (show R from D)) (D := (show R from C)).2
      ((weight_pathRev (R := R) p).trans (h.1.trans (d_comm _ _)))).trans
    (eq_geod_iff (C := (show R from D)) (D := (show R from C)).2
      ((weight_pathRev (R := R) q).trans (h.2.trans (d_comm _ _)))).symm)

/-- The reversal of a class of positive galleries. -/
noncomputable def rev (f : pt C ⟶ pt D) : pt D ⟶ pt C := ((reverse R).map f).unop

@[simp] theorem rev_id (C : R) : rev (𝟙 (pt C)) = 𝟙 (pt C) :=
  congrArg Quiver.Hom.unop ((reverse R).map_id _)

@[simp] theorem rev_comp (f : pt C ⟶ pt D) (g : pt D ⟶ pt E) : rev (f ≫ g) = rev g ≫ rev f :=
  congrArg Quiver.Hom.unop ((reverse R).map_comp f g)

@[simp] theorem weight_rev (f : pt C ⟶ pt D) : weight (rev f) = weight f := by
  obtain ⟨p, rfl⟩ := cls_surjective f
  exact weight_pathRev p

@[simp] theorem rev_geod (C D : R) : rev (geod C D) = geod D C :=
  eq_geod_iff.2 ((weight_rev _).trans ((weight_geod _ _).trans (d_comm _ _)))

@[simp] theorem rev_rev (f : pt C ⟶ pt D) : rev (rev f) = f := by
  induction f using hom_induction with
  | id => simp
  | step D E f hD ih => simp [ih]

/-! ### Greatest common beginnings -/

/-- **The classes of the positive galleries** with the starting point `A`. -/
@[ext] structure PosFrom (A : R) where
  /-- The end. -/
  target : R
  /-- The class of galleries. -/
  hom : pt A ⟶ pt target

namespace PosFrom

theorem mk_eq_mk_comp (f : pt A ⟶ pt X) {u : pt X ⟶ pt Y} (hu : weight u = 0) :
    mk X f = mk Y (f ≫ u) := by
  have h2 := eq_of_weight_eq_zero hu
  obtain rfl : Y = X := congrArg Sigma.fst h2
  have h3 : u = 𝟙 _ := eq_of_heq (Sigma.mk.inj h2).2
  rw [h3, Category.comp_id]

/-- `f ≤ h` if `h` begins with `f`. -/
instance : PartialOrder (PosFrom A) where
  le f h := ∃ u : pt f.target ⟶ pt h.target, f.hom ≫ u = h.hom
  le_refl f := ⟨𝟙 _, Category.comp_id _⟩
  le_trans f g h := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨u ≫ v, by rw [← Category.assoc, hu, hv]⟩
  le_antisymm := by
    rintro ⟨X, f⟩ ⟨Y, g⟩ ⟨u, hu⟩ ⟨v, hv⟩
    have h1 : weight f + weight u = weight g := by rw [← weight_comp]; exact congrArg weight hu
    have h2 : weight g + weight v = weight f := by rw [← weight_comp]; exact congrArg weight hv
    exact (mk_eq_mk_comp f (by omega)).trans (congrArg (mk Y) hu)

theorem le_iff {f h : PosFrom A} : f ≤ h ↔ ∃ u : pt f.target ⟶ pt h.target, f.hom ≫ u = h.hom :=
  Iff.rfl

theorem weight_mono {f h : PosFrom A} (hf : f ≤ h) : weight f.hom ≤ weight h.hom := by
  obtain ⟨u, hu⟩ := hf
  rw [← hu, weight_comp]
  exact Nat.le_add_right _ _

theorem eq_of_le_of_weight_le {f h : PosFrom A} (hf : f ≤ h) (hw : weight h.hom ≤ weight f.hom) :
    f = h := by
  obtain ⟨X, f⟩ := f
  obtain ⟨Y, h⟩ := h
  obtain ⟨u, hu⟩ := hf
  have h1 : weight f + weight u = weight h := by rw [← weight_comp]; exact congrArg weight hu
  replace hw : weight h ≤ weight f := hw
  exact (mk_eq_mk_comp f (by omega)).trans (congrArg (mk Y) hu)

noncomputable instance : OrderBot (PosFrom A) where
  bot := ⟨A, 𝟙 _⟩
  bot_le f := ⟨f.hom, Category.id_comp _⟩

/-- A class of galleries, continued by the minimal galleries to `X`. -/
noncomputable def step (f : PosFrom A) (X : R) : PosFrom A := ⟨X, f.hom ≫ geod f.target X⟩

theorem le_step (f : PosFrom A) (X : R) : f ≤ f.step X := ⟨_, rfl⟩

theorem step_le_step {f : PosFrom A} (h : Btw f.target X Y) : f.step X ≤ f.step Y :=
  ⟨geod X Y, by simp only [step, Category.assoc, geod_comp_geod h]⟩

/-- If `f < h`, then `h` begins with `f`, continued by a step. -/
theorem exists_step_le {f h : PosFrom A} (hf : f < h) : ∃ X, Adj f.target X ∧ f.step X ≤ h := by
  obtain ⟨u, hu⟩ := hf.le
  rcases hom_cases (rev u) with h1 | ⟨X, hX, g, hg⟩
  · refine absurd (eq_of_le_of_weight_le hf.le ?_) hf.ne
    have h2 : weight (rev u) = 0 := congrArg (fun p : Σ D, pt h.target ⟶ pt D => weight p.2) h1
    rw [weight_rev] at h2
    rw [← hu, weight_comp, h2, add_zero]
  · refine ⟨X, hX.symm, rev g, ?_⟩
    have h2 : u = geod f.target X ≫ rev g := by
      rw [← rev_rev u, hg, rev_comp, rev_geod]
    change (f.hom ≫ geod f.target X) ≫ rev g = h.hom
    rw [← hu, h2, Category.assoc]

variable [HasLocalJoins R] [HasAntipode R]

/-- **Local joins of beginnings.** Let `X` and `Y` be adjacent to `C`. There is a point `H` such
that `X` and `Y` lie between `C` and `H`, and every class that begins with `f`, continued by a step
to `X`, and with `f`, continued by a step to `Y`, begins with `f`, continued to `H`. -/
theorem exists_step_join {C X Y : R} (hX : Adj C X) (hY : Adj C Y)
    (hne : ∃ f : PosFrom A, f.target = C ∧ ∃ h, f.step X ≤ h ∧ f.step Y ≤ h) :
    ∃ H, Btw C X H ∧ Btw C Y H ∧ ∀ (f h : PosFrom A), f.target = C → f.step X ≤ h →
      f.step Y ≤ h → f.step H ≤ h := by
  have key : ∀ (f h : PosFrom A), f.target = C → f.step X ≤ h → f.step Y ≤ h → ∃ H,
      Btw C X H ∧ Btw C Y H ∧ f.step H ≤ h ∧ ∀ W, Btw X C W → Btw Y C W → Btw H C W := by
    rintro ⟨C', f⟩ ⟨B, h⟩ hC ⟨(u : pt X ⟶ pt B), hu⟩ ⟨(v : pt Y ⟶ pt B), hv⟩
    obtain rfl : C' = C := hC
    replace hu : (f ≫ geod C' X) ≫ u = h := hu
    replace hv : (f ≫ geod C' Y) ≫ v = h := hv
    have h1 : geod C' X ≫ u = geod C' Y ≫ v :=
      cancel_left (g := f) (((Category.assoc _ _ _).symm.trans (hu.trans hv.symm)).trans
        (Category.assoc _ _ _))
    have h2 := congrArg rev h1
    rw [rev_comp, rev_comp, rev_geod, rev_geod] at h2
    obtain ⟨H, w, h3, h4, h5, -, h6⟩ := exists_of_comp_geod_eq hX.symm hY.symm h2
    refine ⟨H, h3.symm, h4.symm, ⟨rev w, ?_⟩, h6⟩
    have h7 : u = geod X H ≫ rev w := by rw [← rev_rev u, h5, rev_comp, rev_geod]
    change (f ≫ geod C' H) ≫ rev w = h
    rw [← hu, h7, Category.assoc, Category.assoc, geod_comp_geod_assoc h3.symm]
  obtain ⟨f₀, hf₀, h₀, h1, h2⟩ := hne
  obtain ⟨H, h3, h4, -, h5⟩ := key f₀ h₀ hf₀ h1 h2
  refine ⟨H, h3, h4, fun f h hf hX' hY' => ?_⟩
  obtain ⟨H', h6, h7, h8, h9⟩ := key f h hf hX' hY'
  suffices h : H = H' by rwa [h]
  -- both joins lie between the other one and `C`
  have h10 : ∀ {H H' : R}, (∀ W, Btw X C W → Btw Y C W → Btw H C W) → Btw C X H' → Btw C Y H' →
      Btw C H H' := by
    intro H H' hH hX' hY'
    have h1 := hH (opp H') ((btw_opp H' C).of_left hX'.symm).2 ((btw_opp H' C).of_left hY'.symm).2
    have h2 : d H' H + d H (opp H') = d H' (opp H') := btw_opp H' H
    have h3 : d H' C + d C (opp H') = d H' (opp H') := btw_opp H' C
    have h4 : d H C + d C (opp H') = d H (opp H') := h1
    have h5 := d_comm H H'
    have h6 := d_comm H C
    have h7 := d_comm H' C
    unfold Btw
    omega
  have h11 := h10 h5 h6 h7
  have h12 := h10 h9 h3 h4
  unfold Btw at h11 h12
  exact eq_of_d_eq_zero (by have := d_comm H H'; omega)

/-- **A set of classes that is closed under beginnings and local joins** and has bounded weights has
a greatest element. The statement is given for the set of the lower bounds of a set. -/
theorem exists_isGLB {S : Set (PosFrom A)} (hS : S.Nonempty) : ∃ m, IsGLB S m := by
  obtain ⟨s₀, hs₀⟩ := hS
  suffices h : ∀ n, ∀ f ∈ lowerBounds S, weight s₀.hom - weight f.hom = n →
      ∃ m ∈ lowerBounds S, f ≤ m ∧ ∀ g ∈ lowerBounds S, f ≤ g → g ≤ m by
    obtain ⟨m, hm, -, h1⟩ := h _ ⊥ (fun _ _ => bot_le) rfl
    exact ⟨m, hm, fun g hg => h1 g hg bot_le⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f hf hn
    by_cases hmax : ∃ g ∈ lowerBounds S, f < g
    · obtain ⟨g, hg, hfg⟩ := hmax
      -- the maximal elements above the steps from `f`
      have hstep : ∀ X, Adj f.target X → f.step X ∈ lowerBounds S →
          ∃ m ∈ lowerBounds S, f.step X ≤ m ∧ ∀ g ∈ lowerBounds S, f.step X ≤ g → g ≤ m := by
        intro X hX hXS
        refine ih _ ?_ _ hXS rfl
        have h1 : weight (f.step X).hom = weight f.hom + d f.target X := by simp [step]
        have h2 := weight_mono (hXS hs₀)
        have h3 := hX.d_pos
        omega
      obtain ⟨X, hX, hXg⟩ := exists_step_le hfg
      have hXS : f.step X ∈ lowerBounds S := fun s hs => hXg.trans (hg hs)
      obtain ⟨m, hm, hXm, hmS⟩ := hstep X hX hXS
      refine ⟨m, hm, (le_step _ _).trans hXm, fun g' hg' hfg' => ?_⟩
      rcases eq_or_lt_of_le hfg' with rfl | hlt
      · exact (le_step _ _).trans hXm
      obtain ⟨Y, hY, hYg⟩ := exists_step_le hlt
      have hYS : f.step Y ∈ lowerBounds S := fun s hs => hYg.trans (hg' hs)
      obtain ⟨m', hm', hYm, hmS'⟩ := hstep Y hY hYS
      -- the local join of the two steps
      obtain ⟨H, h1, h2, h3⟩ := exists_step_join hX hY ⟨f, rfl, s₀, hXS hs₀, hYS hs₀⟩
      have hHS : f.step H ∈ lowerBounds S := fun s hs => h3 f s rfl (hXS hs) (hYS hs)
      have h4 : f.step H ≤ m := hmS _ hHS (step_le_step h1)
      exact (hmS' g' hg' hYg).trans (hmS _ hm' (((step_le_step h1).trans
        (hmS' _ hHS (step_le_step h2)))))
    · push Not at hmax
      refine ⟨f, hf, le_rfl, fun g hg hfg => ?_⟩
      exact (eq_or_lt_of_le hfg).elim (fun h => h.ge) fun h => absurd h (hmax g hg)

omit [HasLocalJoins R] in
theorem exists_ge_ge (f g : PosFrom A) : ∃ h, f ≤ h ∧ g ≤ h := by
  obtain ⟨Z, u, v, h⟩ := exists_common_right_multiple f.hom g.hom
  exact ⟨⟨Z, f.hom ≫ u⟩, ⟨u, rfl⟩, ⟨v, h⟩⟩

theorem exists_isLUB (f g : PosFrom A) : ∃ m, IsLUB {f, g} m := by
  obtain ⟨h, h1, h2⟩ := exists_ge_ge f g
  obtain ⟨m, hm⟩ := exists_isGLB (S := upperBounds {f, g}) ⟨h, by simp [h1, h2]⟩
  exact ⟨m, fun x hx => hm.2 fun y hy => hy hx, hm.1⟩

/-- **The classes of the positive galleries from a point form a lattice.** -/
noncomputable instance instLattice : Lattice (PosFrom A) where
  inf f g := (exists_isGLB (S := {f, g}) ⟨f, by simp⟩).choose
  inf_le_left f g := (exists_isGLB (S := {f, g}) ⟨f, by simp⟩).choose_spec.1 (by simp)
  inf_le_right f g := (exists_isGLB (S := {f, g}) ⟨f, by simp⟩).choose_spec.1 (by simp)
  le_inf h f g hf hg := (exists_isGLB (S := {f, g}) ⟨f, by simp⟩).choose_spec.2 (by simp [hf, hg])
  sup f g := (exists_isLUB f g).choose
  le_sup_left f g := (exists_isLUB f g).choose_spec.1 (by simp)
  le_sup_right f g := (exists_isLUB f g).choose_spec.1 (by simp)
  sup_le f g h hf hg := (exists_isLUB f g).choose_spec.2 (by simp [hf, hg])

end PosFrom

/-! ### The lattice of the points -/

/-- **The points of `R` with the order based at `A`**: `X ≤ Y` if `X` lies between `A` and `Y`. For
the regions of an arrangement this is the poset of regions with the base region `A`. -/
@[ext] structure BasedAt (A : R) where
  /-- The point. -/
  point : R

namespace BasedAt

instance : PartialOrder (BasedAt A) where
  le X Y := Btw A X.point Y.point
  le_refl X := .right _ _
  le_trans X Y Z h h' := (h'.of_left h).1
  le_antisymm X Y h h' := BasedAt.ext (eq_of_d_eq_zero (by
    have h1 := d_comm X.point Y.point
    change d A X.point + d X.point Y.point = d A Y.point at h
    change d A Y.point + d Y.point X.point = d A X.point at h'
    omega))

theorem le_iff_btw {X Y : BasedAt A} : X ≤ Y ↔ Btw A X.point Y.point := Iff.rfl

/-- The class of the minimal galleries from `A` to a point. -/
noncomputable def minimal (X : BasedAt A) : PosFrom A := ⟨X.point, geod A X.point⟩

/-- **The points are an interval in the lattice of the positive galleries.** -/
theorem minimal_le_minimal {X Y : BasedAt A} : minimal X ≤ minimal Y ↔ X ≤ Y := by
  refine ⟨fun ⟨(u : pt X.point ⟶ pt Y.point), hu⟩ => ?_, fun h =>
    ⟨geod X.point Y.point, geod_comp_geod h⟩⟩
  have h1 : d A X.point + weight u = d A Y.point := by
    rw [← weight_geod, ← weight_geod, ← weight_comp]
    exact congrArg weight hu
  have h2 := d_le_weight u
  have h3 := d_triangle A X.point Y.point
  change d A X.point + d X.point Y.point = d A Y.point
  change d X.point Y.point ≤ weight u at h2
  omega

/-- Every beginning of a minimal gallery is minimal. -/
theorem exists_minimal_eq {f : PosFrom A} {X : BasedAt A} (h : f ≤ minimal X) :
    ∃ Y : BasedAt A, minimal Y = f := by
  obtain ⟨Y, f⟩ := f
  obtain ⟨(u : pt Y ⟶ pt X.point), hu⟩ := h
  refine ⟨⟨Y⟩, congrArg (PosFrom.mk Y) (eq_geod_iff.2 ?_).symm⟩
  have h1 : weight f + weight u = d A X.point := by
    rw [← weight_geod, ← weight_comp]
    exact congrArg weight hu
  have h2 := d_le_weight u
  have h3 := d_le_weight f
  have h4 := d_triangle A Y X.point
  change weight f = d A Y
  omega

instance : OrderBot (BasedAt A) where
  bot := ⟨A⟩
  bot_le _ := .left _ _

instance [HasAntipode R] : OrderTop (BasedAt A) where
  top := ⟨opp A⟩
  le_top X := btw_opp A X.point

variable [HasLocalJoins R] [HasAntipode R]

theorem exists_isGLB {S : Set (BasedAt A)} (hS : S.Nonempty) : ∃ m, IsGLB S m := by
  obtain ⟨m, hm⟩ := PosFrom.exists_isGLB (hS.image minimal)
  obtain ⟨X₀, hX₀⟩ := hS
  obtain ⟨M, rfl⟩ := exists_minimal_eq (hm.1 (Set.mem_image_of_mem _ hX₀))
  refine ⟨M, fun X hX => minimal_le_minimal.1 (hm.1 (Set.mem_image_of_mem _ hX)), fun X hX => ?_⟩
  refine minimal_le_minimal.1 (hm.2 ?_)
  rintro _ ⟨Y, hY, rfl⟩
  exact minimal_le_minimal.2 (hX hY)

theorem exists_isLUB (S : Set (BasedAt A)) : ∃ m, IsLUB S m := by
  obtain ⟨m, hm⟩ := exists_isGLB (S := upperBounds S) ⟨⊤, fun _ _ => le_top⟩
  exact ⟨m, fun x hx => hm.2 fun y hy => hy hx, hm.1⟩

/-- **The points of `R` form a lattice** with respect to the order based at `A`. For the regions of
a simplicial arrangement this is a theorem of A. Björner, P. Edelman and G. M. Ziegler. -/
noncomputable instance instLattice : Lattice (BasedAt A) where
  inf f g := (exists_isGLB (S := {f, g}) ⟨f, by simp⟩).choose
  inf_le_left f g := (exists_isGLB (S := {f, g}) ⟨f, by simp⟩).choose_spec.1 (by simp)
  inf_le_right f g := (exists_isGLB (S := {f, g}) ⟨f, by simp⟩).choose_spec.1 (by simp)
  le_inf h f g hf hg := (exists_isGLB (S := {f, g}) ⟨f, by simp⟩).choose_spec.2 (by simp [hf, hg])
  sup f g := (exists_isLUB {f, g}).choose
  le_sup_left f g := (exists_isLUB {f, g}).choose_spec.1 (by simp)
  le_sup_right f g := (exists_isLUB {f, g}).choose_spec.1 (by simp)
  sup_le f g h hf hg := (exists_isLUB {f, g}).choose_spec.2 (by simp [hf, hg])

end BasedAt

/-! ### The groupoid -/

/-- **The morphisms of the groupoid of galleries** with the starting point `A`. -/
@[ext] structure GalFrom (A : R) where
  /-- The end. -/
  target : R
  /-- The morphism. -/
  hom : gpt A ⟶ gpt target

namespace GalFrom

variable [HasLocalJoins R] [HasAntipode R]

/-- `f ≤ h` if `f⁻¹ h` is a class of positive galleries. -/
instance : PartialOrder (GalFrom A) where
  le f h := ∃ u : pt f.target ⟶ pt h.target, f.hom ≫ gmk u = h.hom
  le_refl f := ⟨𝟙 _, by rw [gmk_id, Category.comp_id]⟩
  le_trans f g h := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨u ≫ v, by rw [gmk_comp, ← Category.assoc, hu, hv]⟩
  le_antisymm := by
    rintro ⟨X, f⟩ ⟨Y, g⟩ ⟨(u : pt X ⟶ pt Y), hu⟩ ⟨(v : pt Y ⟶ pt X), hv⟩
    replace hu : f ≫ gmk u = g := hu
    replace hv : g ≫ gmk v = f := hv
    have h1 : u ≫ v = 𝟙 _ := gmk_injective (by
      rw [gmk_comp, gmk_id, ← cancel_epi f, ← Category.assoc, hu, hv, Category.comp_id])
    have h2 : weight u + weight v = 0 := by rw [← weight_comp, h1, weight_id]
    have h3 := eq_of_weight_eq_zero (f := u) (by omega)
    obtain rfl : Y = X := congrArg Sigma.fst h3
    have h4 : u = 𝟙 _ := eq_of_heq (Sigma.mk.inj h3).2
    rw [← hu, h4, gmk_id, Category.comp_id]

/-- The morphisms `t⁻¹ h` for a fixed class `t` of positive galleries. -/
noncomputable def ofPos (t : pt B ⟶ pt A) (f : PosFrom B) : GalFrom A :=
  ⟨f.target, inv (gmk t) ≫ gmk f.hom⟩

/-- The classes of positive galleries are an upper set in the morphisms of the groupoid. -/
theorem ofPos_le_ofPos {t : pt B ⟶ pt A} {f h : PosFrom B} : ofPos t f ≤ ofPos t h ↔ f ≤ h := by
  refine exists_congr fun (u : pt f.target ⟶ pt h.target) => ?_
  change (inv (gmk t) ≫ gmk f.hom) ≫ gmk u = inv (gmk t) ≫ gmk h.hom ↔ _
  rw [Category.assoc, cancel_epi, ← gmk_comp]
  exact ⟨fun h => gmk_injective h, fun h => congrArg gmk h⟩

theorem exists_ofPos_eq {t : pt B ⟶ pt A} {f : PosFrom B} {g : GalFrom A} (h : ofPos t f ≤ g) :
    ∃ g', ofPos t g' = g := by
  obtain ⟨(u : pt f.target ⟶ pt g.target), hu⟩ := h
  refine ⟨⟨g.target, f.hom ≫ u⟩, GalFrom.ext rfl (heq_of_eq ?_)⟩
  rw [← hu]
  change inv (gmk t) ≫ gmk (f.hom ≫ u) = (inv (gmk t) ≫ gmk f.hom) ≫ gmk u
  rw [gmk_comp, Category.assoc]

omit [HasLocalJoins R] in
/-- Finitely many morphisms have a common denominator. -/
theorem exists_forall_ofPos_eq {S : Set (GalFrom A)} (hS : S.Finite) :
    ∃ (B : R) (t : pt B ⟶ pt A), ∀ f ∈ S, ∃ f', ofPos t f' = f := by
  obtain ⟨B, t, ht⟩ := exists_common_denominator hS.toFinset (fun f => f.target) fun f => f.hom
  refine ⟨B, t, fun f hf => ?_⟩
  obtain ⟨h, hh⟩ := ht f (hS.mem_toFinset.2 hf)
  refine ⟨⟨f.target, h⟩, GalFrom.ext rfl (heq_of_eq ?_)⟩
  change inv (gmk t) ≫ gmk h = f.hom
  rw [← hh, IsIso.inv_hom_id_assoc]

/-- **Finitely many morphisms of the groupoid of galleries have a greatest lower bound.** -/
theorem exists_isGLB {S : Set (GalFrom A)} (hS : S.Finite) (hne : S.Nonempty) : ∃ m, IsGLB S m := by
  -- greatest lower bounds among the morphisms with a fixed denominator
  have key : ∀ (B : R) (t : pt B ⟶ pt A), (∀ f ∈ S, ∃ f', ofPos t f' = f) →
      ∃ m ∈ lowerBounds S, (∃ m', ofPos t m' = m) ∧
        ∀ f ∈ lowerBounds S, (∃ f', ofPos t f' = f) → f ≤ m := by
    intro B t ht
    obtain ⟨m, hm⟩ := PosFrom.exists_isGLB (S := {f | ofPos t f ∈ S}) (by
      obtain ⟨f, hf⟩ := hne
      obtain ⟨f', rfl⟩ := ht f hf
      exact ⟨f', hf⟩)
    refine ⟨ofPos t m, fun f hf => ?_, ⟨m, rfl⟩, ?_⟩
    · obtain ⟨f', rfl⟩ := ht f hf
      exact ofPos_le_ofPos.2 (hm.1 hf)
    · rintro _ hf ⟨f, rfl⟩
      exact ofPos_le_ofPos.2 (hm.2 fun g hg => ofPos_le_ofPos.1 (hf hg))
  obtain ⟨B, t, ht⟩ := exists_forall_ofPos_eq hS
  obtain ⟨m, hm, ⟨m₀, hm₀⟩, hmax⟩ := key B t ht
  refine ⟨m, hm, fun f hf => ?_⟩
  -- a common denominator of `t⁻¹` and `f`
  obtain ⟨D, s, hs⟩ := exists_forall_ofPos_eq (S := {ofPos t ⊥, f}) (by simp)
  obtain ⟨b, hb⟩ := hs (ofPos t ⊥) (by simp)
  have hts : ∀ g : GalFrom A, ofPos t ⊥ ≤ g → ∃ g', ofPos s g' = g := fun g hg =>
    exists_ofPos_eq (hb.le.trans hg)
  have hbot : ∀ g', ofPos t ⊥ ≤ ofPos t g' := fun g' => ofPos_le_ofPos.2 bot_le
  obtain ⟨n, hn, -, hnmax⟩ := key D s fun g hg => by
    obtain ⟨g', rfl⟩ := ht g hg
    exact hts _ (hbot g')
  have h1 : m ≤ n := hnmax m hm (hts m (hm₀ ▸ hbot m₀))
  refine (hnmax f hf (hs f (by simp))).trans (hmax n hn ?_)
  exact exists_ofPos_eq ((hm₀ ▸ hbot m₀ : ofPos t ⊥ ≤ m).trans h1)

theorem exists_ge_ge (f g : GalFrom A) : ∃ h, f ≤ h ∧ g ≤ h := by
  obtain ⟨B, t, ht⟩ := exists_forall_ofPos_eq (S := {f, g}) (by simp)
  obtain ⟨f', rfl⟩ := ht f (by simp)
  obtain ⟨g', rfl⟩ := ht g (by simp)
  obtain ⟨h, h1, h2⟩ := PosFrom.exists_ge_ge f' g'
  exact ⟨ofPos t h, ofPos_le_ofPos.2 h1, ofPos_le_ofPos.2 h2⟩

theorem exists_isLUB (f g : GalFrom A) : ∃ m, IsLUB {f, g} m := by
  obtain ⟨B, t, ht⟩ := exists_forall_ofPos_eq (S := {f, g}) (by simp)
  obtain ⟨f', rfl⟩ := ht f (by simp)
  obtain ⟨g', rfl⟩ := ht g (by simp)
  refine ⟨ofPos t (f' ⊔ g'), ?_, fun x hx => ?_⟩
  · rintro _ (rfl | rfl)
    · exact ofPos_le_ofPos.2 le_sup_left
    · exact ofPos_le_ofPos.2 le_sup_right
  · obtain ⟨x', rfl⟩ := exists_ofPos_eq (hx (Set.mem_insert _ _))
    exact ofPos_le_ofPos.2 (sup_le (ofPos_le_ofPos.1 (hx (by simp)))
      (ofPos_le_ofPos.1 (hx (by simp))))

/-- **The morphisms of the groupoid of galleries that start in a point form a lattice.** -/
noncomputable instance instLattice : Lattice (GalFrom A) where
  inf f g := (exists_isGLB (S := {f, g}) (by simp) ⟨f, by simp⟩).choose
  inf_le_left f g := (exists_isGLB (S := {f, g}) (by simp) ⟨f, by simp⟩).choose_spec.1 (by simp)
  inf_le_right f g := (exists_isGLB (S := {f, g}) (by simp) ⟨f, by simp⟩).choose_spec.1 (by simp)
  le_inf h f g hf hg :=
    (exists_isGLB (S := {f, g}) (by simp) ⟨f, by simp⟩).choose_spec.2 (by simp [hf, hg])
  sup f g := (exists_isLUB f g).choose
  le_sup_left f g := (exists_isLUB f g).choose_spec.1 (by simp)
  le_sup_right f g := (exists_isLUB f g).choose_spec.1 (by simp)
  sup_le f g h hf hg := (exists_isLUB f g).choose_spec.2 (by simp [hf, hg])

/-- The vertex group acts by composition on the left. -/
instance : MulAction (gpt A ⟶ gpt A) (GalFrom A) where
  smul x f := ⟨f.target, x ≫ f.hom⟩
  one_smul f := congrArg (mk f.target) (Category.id_comp f.hom)
  mul_smul x y f := congrArg (mk f.target) (Category.assoc x y f.hom)

omit [HasLocalJoins R] [HasAntipode R] in
theorem smul_def (x : gpt A ⟶ gpt A) (f : GalFrom A) : x • f = ⟨f.target, x ≫ f.hom⟩ := rfl

theorem smul_le_smul_iff {x : gpt A ⟶ gpt A} {f g : GalFrom A} : x • f ≤ x • g ↔ f ≤ g := by
  refine exists_congr fun (u : pt f.target ⟶ pt g.target) => ?_
  change (x ≫ f.hom) ≫ gmk u = x ≫ g.hom ↔ _
  rw [Category.assoc, cancel_epi]

omit [HasLocalJoins R] [HasAntipode R] in
/-- The action of the vertex group is free. -/
theorem eq_one_of_smul_eq {x : gpt A ⟶ gpt A} {f : GalFrom A} (h : x • f = f) : x = 1 := by
  have h1 : x ≫ f.hom = f.hom := eq_of_heq ((GalFrom.mk.injEq ..).mp h).2
  rw [← cancel_mono f.hom, h1]
  exact (Category.id_comp _).symm

end GalFrom

/-- **The vertex groups of the groupoid of galleries are torsion free.** -/
theorem eq_one_of_pow_eq_one [HasLocalJoins R] [HasAntipode R] {x : gpt A ⟶ gpt A} {n : ℕ}
    (hn : n ≠ 0) (hx : x ^ n = 1) : x = 1 := by
  let S : Set (GalFrom A) := Set.range fun k : Fin n => x ^ k.1 • (⟨A, 𝟙 _⟩ : GalFrom A)
  have hmem : ∀ k : ℕ, x ^ k • (⟨A, 𝟙 _⟩ : GalFrom A) ∈ S := fun k =>
    ⟨⟨k % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩, by
      change x ^ (k % n) • _ = _
      rw [← pow_mod_orderOf x k, ← pow_mod_orderOf x (k % n),
        Nat.mod_mod_of_dvd _ (orderOf_dvd_of_pow_eq_one hx)]⟩
  obtain ⟨m, hm⟩ := GalFrom.exists_isGLB (Set.finite_range _ : S.Finite) ⟨_, hmem 0⟩
  have key : ∀ y : gpt A ⟶ gpt A, (∀ f ∈ S, y • f ∈ S) → y⁻¹ • m ≤ m := fun y hy => by
    refine hm.2 fun f hf => ?_
    rw [← GalFrom.smul_le_smul_iff (x := y), smul_inv_smul]
    exact hm.1 (hy f hf)
  have h1 : x⁻¹ • m ≤ m := key x (by
    rintro _ ⟨k, rfl⟩
    change x • x ^ k.1 • _ ∈ S
    rw [smul_smul, ← pow_succ']
    exact hmem _)
  have h2 : x • m ≤ m := by
    have h3 : (x ^ (n - 1))⁻¹ = x := by
      rw [inv_eq_iff_mul_eq_one, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn), hx]
    refine h3 ▸ key (x ^ (n - 1)) ?_
    rintro _ ⟨k, rfl⟩
    change x ^ (n - 1) • x ^ k.1 • _ ∈ S
    rw [smul_smul, ← pow_add]
    exact hmem _
  refine GalFrom.eq_one_of_smul_eq (f := m) (le_antisymm h2 ?_)
  have h3 := (GalFrom.smul_le_smul_iff (x := x)).2 h1
  rwa [smul_inv_smul] at h3

/-- **The vertex groups of the groupoid of galleries are torsion free**, in the form that commuting
elements with the same `n`-th power are equal. -/
instance isMulTorsionFree_vertexGroup [HasLocalJoins R] [HasAntipode R] :
    IsMulTorsionFree (gpt A ⟶ gpt A) where
  eq_of_pow_eq_pow_of_commute n hn a b hab h := by
    rw [← mul_inv_eq_one]
    exact eq_one_of_pow_eq_one hn (by rw [hab.inv_right.mul_pow, inv_pow, h, mul_inv_cancel])

end TopComb.Gallery
