module

public import Mathlib.GroupTheory.Congruence.Defs
public import TauCeti.GroupTheory.Coxeter.Artin
public import TopComb.Arrangement.Deligne.CoxeterGalleries
public import TopComb.Arrangement.Deligne.GalleryLattice

/-!
# Artin groups of finite type

Let `(W, S)` be a Coxeter system with Coxeter matrix `M`. The Artin group `A` of `M` has a generator
for every element of `S`, and its relations are the braid relations. The module compares `A` with
the groupoid of galleries of the chambers of `W`. A generator acts on the morphisms with source `1`
by a step to the adjacent chamber, and this action of `A` is simply transitive. So the pure Artin
group, the kernel of `A → W`, is the vertex group of the groupoid. This holds for all Coxeter
systems.

If `W` is finite, then the theorems on the groupoid of galleries give the theorems of E. Brieskorn,
K. Saito and P. Deligne on the Artin groups of finite type: the monoid with the same presentation
embeds in `A`, every element of `A` is a quotient of two elements of the monoid, the divisibility
order on `A` is a lattice order that is invariant under the multiplication on the left, and `A` is
torsion-free.

## Main definitions and results

* `Gallery.Chambers.artinEquiv`: the bijection of `A` with the morphisms with source `1`;
* `Gallery.Chambers.pureArtinEquiv`: the pure Artin group is the vertex group of the groupoid of
  galleries;
* `Gallery.Chambers.prod_gen_eq_iff_braidEquivalent`: two positive words are equal in `A` if and
  only if they are related by braid moves;
* `Gallery.Chambers.exists_eq_inv_mul_prod_gen`: every element is a quotient of positive words;
* `Gallery.Chambers.artinEquiv_le_iff` and `Gallery.Chambers.artinEquiv_mul_le_mul_iff`: the lattice
  order;
* `Gallery.Chambers.artin_eq_one_of_pow_eq_one`: Artin groups of finite type are torsion-free.

## References

* E. Brieskorn, K. Saito, *Artin-Gruppen und Coxeter-Gruppen*, Invent. Math. 17 (1972), 245–271.
* P. Deligne, *Les immeubles des groupes de tresses généralisés*, Invent. Math. 17 (1972), 273–302.
-/

@[expose] public section

open CategoryTheory TauCeti

namespace TopComb.Gallery

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

namespace Chambers

variable (cs : CoxeterSystem M W)

/-! ### Steps -/

/-- The morphism `f`, continued by the minimal galleries to `X`. -/
noncomputable def gstep {A : Chambers cs} (f : GalFrom A) (X : Chambers cs) : GalFrom A :=
  ⟨X, f.hom ≫ gmk (geod f.target X)⟩

/-- The morphism `f`, continued by the inverse of the minimal galleries from `X`. -/
noncomputable def gback {A : Chambers cs} (f : GalFrom A) (X : Chambers cs) : GalFrom A :=
  ⟨X, f.hom ≫ inv (gmk (geod X f.target))⟩

variable {cs} {A : Chambers cs}

theorem gback_gstep (f : GalFrom A) (X : Chambers cs) : gback cs (gstep cs f X) f.target = f :=
  GalFrom.ext rfl (heq_of_eq (by simp [gback, gstep]))

theorem gstep_gback (f : GalFrom A) (X : Chambers cs) : gstep cs (gback cs f X) f.target = f :=
  GalFrom.ext rfl (heq_of_eq (by simp [gback, gstep]))

theorem gstep_gstep (f : GalFrom A) {X Y : Chambers cs} (h : Btw f.target X Y) :
    gstep cs (gstep cs f X) Y = gstep cs f Y :=
  GalFrom.ext rfl (heq_of_eq (by
    simp only [gstep, Category.assoc, ← gmk_comp, geod_comp_geod h]))

theorem gstep_self (f : GalFrom A) : gstep cs f f.target = f :=
  GalFrom.ext rfl (heq_of_eq (by simp [gstep]))

/-- The chamber `u s i`. -/
def nbr (X : Chambers cs) (i : B) : Chambers cs := ⟨X.elt * cs.simple i⟩

@[simp] theorem nbr_nbr (X : Chambers cs) (i : B) : nbr (nbr X i) i = X := by
  ext
  simp [nbr]

/-- The step to the chamber `u s i` as a permutation of the morphisms with a fixed source. -/
noncomputable def stepPerm (A : Chambers cs) (i : B) : Equiv.Perm (GalFrom A) where
  toFun f := gstep cs f (nbr f.target i)
  invFun f := gback cs f (nbr f.target i)
  left_inv f := by
    change gback cs (gstep cs f _) (nbr (nbr f.target i) i) = f
    rw [nbr_nbr, gback_gstep]
  right_inv f := by
    change gstep cs (gback cs f _) (nbr (nbr f.target i) i) = f
    rw [nbr_nbr, gstep_gback]

theorem unop_prod_stepPerm {ω : List B} (hω : cs.IsReduced ω) (f : GalFrom A) :
    MulOpposite.unop (ω.map fun i => MulOpposite.op (stepPerm A i)).prod f =
      gstep cs f ⟨f.target.elt * cs.wordProd ω⟩ := by
  induction ω generalizing f with
  | nil => simpa using (gstep_self f).symm
  | cons i ω ih =>
    have h1 : cs.IsReduced ω := hω.drop 1
    rw [List.map_cons, List.prod_cons, MulOpposite.unop_mul, Equiv.Perm.mul_apply,
      MulOpposite.unop_op, ih h1]
    change gstep cs (gstep cs f ⟨f.target.elt * cs.simple i⟩)
      ⟨f.target.elt * cs.simple i * cs.wordProd ω⟩ = _
    rw [gstep_gstep, cs.wordProd_cons, mul_assoc]
    refine (btw_mul f.target.elt (cs.simple i) (cs.wordProd ω)).2 ?_
    rw [← cs.wordProd_cons, hω.eq, h1.eq, cs.length_simple, List.length_cons, add_comm]

/-- The action of the Artin group on the morphisms with a fixed source, on the right. -/
noncomputable def artinAction (A : Chambers cs) : ArtinGroup M →* (Equiv.Perm (GalFrom A))ᵐᵒᵖ :=
  ArtinGroup.lift M (fun i => MulOpposite.op (stepPerm A i)) fun i j => by
    refine MulOpposite.unop_injective (Equiv.ext fun f => ?_)
    rw [unop_prod_stepPerm (CoxeterSystem.isReduced_braidWord cs i j),
      unop_prod_stepPerm (CoxeterSystem.isReduced_braidWord cs j i), cs.wordProd_braidWord_eq]

/-- The morphism `f`, continued by an element of the Artin group. -/
noncomputable def act (f : GalFrom A) (a : ArtinGroup M) : GalFrom A :=
  MulOpposite.unop (artinAction A a) f

@[simp] theorem act_one (f : GalFrom A) : act f 1 = f := by simp [act]

@[simp] theorem act_mul (f : GalFrom A) (a b : ArtinGroup M) : act f (a * b) = act (act f a) b := by
  simp [act]

theorem act_gen (f : GalFrom A) (i : B) :
    act f (ArtinGroup.gen M i) = gstep cs f (nbr f.target i) := by
  rw [act, artinAction, ArtinGroup.lift_gen]
  rfl

theorem act_injective (a : ArtinGroup M) : Function.Injective fun f : GalFrom A => act f a :=
  (MulOpposite.unop (artinAction A a)).injective

/-! ### Products in the Artin group -/

variable (cs) in
/-- The class of a morphism of the groupoid of galleries in the Artin group. -/
noncomputable def toArtin {X Y : Gal (Chambers cs)} (g : X ⟶ Y) : ArtinGroup M :=
  galEval cs (ArtinGroup.gen M) (ArtinGroup.prod_map_gen_braidWord M) g

@[simp] theorem toArtin_id (X : Gal (Chambers cs)) : toArtin cs (𝟙 X) = 1 := galEval_id ..

@[simp] theorem toArtin_comp {X Y Z : Gal (Chambers cs)} (g : X ⟶ Y) (h : Y ⟶ Z) :
    toArtin cs (g ≫ h) = toArtin cs g * toArtin cs h := galEval_comp ..

@[simp] theorem toArtin_inv {X Y : Gal (Chambers cs)} (g : X ⟶ Y) :
    toArtin cs (inv g) = (toArtin cs g)⁻¹ := galEval_inv ..

theorem toArtin_step (X : Chambers cs) (i : B) :
    toArtin cs (gmk (geod X (nbr X i))) = ArtinGroup.gen M i := by
  rw [toArtin, galEval_gmk, eval_geod]
  change reducedProd cs _ _ (X.elt⁻¹ * (X.elt * cs.simple i)) = _
  rw [inv_mul_cancel_left, reducedProd_simple]

theorem toArtin_act (f : GalFrom A) (a : ArtinGroup M) :
    toArtin cs (act f a).hom = toArtin cs f.hom * a := by
  induction a using ArtinGroup.gen_induction_on generalizing f with
  | gen i => rw [act_gen, gstep, toArtin_comp, toArtin_step]
  | one => rw [act_one, mul_one]
  | mul a b ha hb => rw [act_mul, hb, ha, mul_assoc]
  | inv a ha =>
    have h := ha (act f a⁻¹)
    rw [← act_mul, inv_mul_cancel, act_one] at h
    rw [h, mul_inv_cancel_right]

theorem act_toArtin {X Y : Chambers cs} (h : gpt A ⟶ gpt X) (g : gpt X ⟶ gpt Y) :
    act ⟨X, h⟩ (toArtin cs g) = ⟨Y, h ≫ g⟩ := by
  induction g using gal_induction with
  | h_mk C D g =>
    induction g using hom_induction with
    | id => simp
    | step D E g hD ih =>
      obtain ⟨i, hi⟩ := adj_iff.1 hD
      obtain rfl : E = nbr D i := Chambers.ext hi
      rw [gmk_comp, toArtin_comp, act_mul, ih, toArtin_step, act_gen, gstep, Category.assoc]
  | h_inv C D g ih =>
    refine act_injective (toArtin cs g) ?_
    change act (act _ _) _ = act _ _
    rw [toArtin_inv, ← act_mul, inv_mul_cancel, act_one, ih, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]
  | h_comp C D E g g' ih ih' => rw [toArtin_comp, act_mul, ih, ih', Category.assoc]

variable (cs) in
/-- **The Artin group acts simply transitively on the morphisms with source `1`** in the groupoid of
the galleries. The bijection sends a generator to the step to the adjacent chamber. -/
noncomputable def artinEquiv : ArtinGroup M ≃ GalFrom (⟨1⟩ : Chambers cs) where
  toFun a := act ⟨⟨1⟩, 𝟙 _⟩ a
  invFun f := toArtin cs f.hom
  left_inv a := by simp [toArtin_act]
  right_inv f := (act_toArtin _ _).trans (GalFrom.ext rfl (heq_of_eq (Category.id_comp _)))

theorem target_act (f : GalFrom A) (a : ArtinGroup M) :
    (act f a).target.elt = f.target.elt * ArtinGroup.toCoxeterGroup cs a := by
  induction a using ArtinGroup.gen_induction_on generalizing f with
  | gen i => rw [act_gen, ArtinGroup.toCoxeterGroup_gen]; rfl
  | one => simp
  | mul a b ha hb => rw [act_mul, hb, ha, map_mul, mul_assoc]
  | inv a ha =>
    have h := ha (act f a⁻¹)
    rw [← act_mul, inv_mul_cancel, act_one] at h
    rw [h, map_inv, mul_inv_cancel_right]

@[simp] theorem target_artinEquiv (a : ArtinGroup M) :
    (artinEquiv cs a).target.elt = ArtinGroup.toCoxeterGroup cs a :=
  (target_act _ _).trans (one_mul _)

theorem toCoxeterGroup_toArtin {X Y : Chambers cs} (g : gpt X ⟶ gpt Y) :
    ArtinGroup.toCoxeterGroup cs (toArtin cs g) = X.elt⁻¹ * Y.elt := by
  have h := target_act (cs := cs) ⟨X, 𝟙 _⟩ (toArtin cs g)
  rw [act_toArtin] at h
  exact eq_inv_mul_of_mul_eq h.symm

variable (cs) in
/-- The homomorphism from a vertex group of the groupoid of galleries to the pure Artin group. -/
noncomputable def pureArtinHom (X : Chambers cs) :
    (gpt X ⟶ gpt X) →* (ArtinGroup.toCoxeterGroup cs).ker where
  toFun g := ⟨toArtin cs g, by rw [MonoidHom.mem_ker, toCoxeterGroup_toArtin, inv_mul_cancel]⟩
  map_one' := Subtype.ext (toArtin_id (gpt X))
  map_mul' g h := Subtype.ext (toArtin_comp (cs := cs) g h)

variable (cs) in
/-- **The pure Artin group is the vertex group of the groupoid of galleries.** This holds for every
Coxeter system. -/
noncomputable def pureArtinEquiv (X : Chambers cs) :
    (gpt X ⟶ gpt X) ≃* (ArtinGroup.toCoxeterGroup cs).ker := by
  refine MulEquiv.ofBijective (pureArtinHom cs X) ⟨fun g h hgh => ?_, fun a => ?_⟩
  · have h1 := congrArg (fun a => act (⟨X, 𝟙 _⟩ : GalFrom X) a) (congrArg Subtype.val hgh)
    change act (⟨X, 𝟙 _⟩ : GalFrom X) (toArtin cs g) = act ⟨X, 𝟙 _⟩ (toArtin cs h) at h1
    rw [act_toArtin, act_toArtin, Category.id_comp, Category.id_comp] at h1
    exact eq_of_heq ((GalFrom.mk.injEq ..).mp h1).2
  · obtain ⟨a, ha⟩ := a
    obtain ⟨Y, g, hg⟩ : ∃ (Y : Chambers cs) (g : gpt X ⟶ gpt Y),
      act (⟨X, 𝟙 _⟩ : GalFrom X) a = ⟨Y, g⟩ := ⟨_, _, rfl⟩
    have h1 := target_act (cs := cs) (⟨X, 𝟙 _⟩ : GalFrom X) a
    rw [hg, MonoidHom.mem_ker.1 ha, mul_one] at h1
    obtain rfl : Y = X := Chambers.ext h1
    have h2 := toArtin_act (cs := cs) (⟨Y, 𝟙 _⟩ : GalFrom Y) a
    rw [hg, toArtin_id, one_mul] at h2
    exact ⟨g, Subtype.ext h2⟩

/-! ### Positive words -/

/-- The positive gallery `f`, continued by the steps of a word. -/
noncomputable def posAct (f : PosFrom A) : List B → PosFrom A
  | [] => f
  | i :: ω => posAct (f.step (nbr f.target i)) ω

/-- A positive gallery as a morphism of the groupoid. -/
noncomputable def posEmb (f : PosFrom A) : GalFrom A := ⟨f.target, gmk f.hom⟩

theorem posEmb_injective [Finite W] : Function.Injective (posEmb (A := A)) := by
  rintro ⟨X, f⟩ ⟨Y, g⟩ h
  obtain ⟨rfl, h2⟩ := (GalFrom.mk.injEq ..).mp h
  exact PosFrom.ext rfl (heq_of_eq (gmk_injective (eq_of_heq h2)))

theorem posEmb_posAct (f : PosFrom A) (ω : List B) :
    posEmb (posAct f ω) = act (posEmb f) (ω.map (ArtinGroup.gen M)).prod := by
  induction ω generalizing f with
  | nil => simp [posAct]
  | cons i ω ih =>
    rw [posAct, ih, List.map_cons, List.prod_cons, act_mul, act_gen]
    exact congrArg (act · _) (GalFrom.ext rfl (heq_of_eq (gmk_comp _ _)))

theorem eval_posAct {N : Type*} [Monoid N] (e : B → N)
    (he : ∀ i j, ((CoxeterSystem.braidWord M i j).map e).prod =
      ((CoxeterSystem.braidWord M j i).map e).prod) (f : PosFrom A) (ω : List B) :
    eval cs e he (posAct f ω).hom = eval cs e he f.hom * (ω.map e).prod := by
  induction ω generalizing f with
  | nil => simp [posAct]
  | cons i ω ih =>
    have h1 : eval cs e he (f.step (nbr f.target i)).hom = eval cs e he f.hom * e i := by
      rw [PosFrom.step, eval_comp, eval_geod]
      change _ * reducedProd cs _ _ (f.target.elt⁻¹ * (f.target.elt * cs.simple i)) = _
      rw [inv_mul_cancel_left, reducedProd_simple]
    rw [posAct, ih, h1, List.map_cons, List.prod_cons, mul_assoc]

/-- Every positive gallery is given by a word. -/
theorem exists_posAct_eq {X Y : Chambers cs} (h : pt A ⟶ pt X) (g : pt X ⟶ pt Y) :
    ∃ ω : List B, posAct ⟨X, h⟩ ω = ⟨Y, h ≫ g⟩ := by
  have happ : ∀ (ω ω' : List B) (f : PosFrom A), posAct f (ω ++ ω') = posAct (posAct f ω) ω' := by
    intro ω ω'
    induction ω with
    | nil => exact fun f => rfl
    | cons i ω ih => exact fun f => ih _
  induction g using hom_induction with
  | id => exact ⟨[], PosFrom.ext rfl (heq_of_eq (Category.comp_id h).symm)⟩
  | step D E g hD ih =>
    obtain ⟨ω, hω⟩ := ih
    obtain ⟨i, hi⟩ := adj_iff.1 hD
    obtain rfl : E = nbr D i := Chambers.ext hi
    refine ⟨ω ++ [i], ?_⟩
    rw [happ, hω, ← Category.assoc]
    rfl

/-- The image of a positive gallery in the Artin group is the product of a positive word. -/
theorem exists_prod_gen_eq_toArtin {X Y : Chambers cs} (g : pt X ⟶ pt Y) :
    ∃ ω : List B, (ω.map (ArtinGroup.gen M)).prod = toArtin cs (gmk g) := by
  obtain ⟨ω, hω⟩ := exists_posAct_eq (𝟙 (pt X)) g
  refine ⟨ω, ?_⟩
  have h1 := congrArg (fun f : PosFrom X => toArtin cs (posEmb f).hom) hω
  change toArtin cs (posEmb (posAct _ ω)).hom = toArtin cs (gmk (𝟙 (pt X) ≫ g)) at h1
  rw [posEmb_posAct, toArtin_act, Category.id_comp] at h1
  change toArtin cs (gmk (𝟙 (pt X))) * _ = _ at h1
  rwa [gmk_id, toArtin_id, one_mul] at h1

variable (M) in
/-- The congruence of the words that are related by braid moves. Its quotient is the monoid with the
presentation of the Artin group. -/
def braidCon : Con (FreeMonoid B) where
  r v w := CoxeterSystem.BraidEquivalent M v.toList w.toList
  iseqv := ⟨fun _ => .refl _, .symm, .trans⟩
  mul' h h' := h.append h'

/-- **The Artin monoid embeds in the Artin group** (E. Brieskorn and K. Saito, P. Deligne): two
positive words represent the same element of an Artin group of finite type if and only if they are
related by a sequence of braid moves. -/
theorem prod_gen_eq_iff_braidEquivalent [Finite W] (cs : CoxeterSystem M W) {v w : List B} :
    (v.map (ArtinGroup.gen M)).prod = (w.map (ArtinGroup.gen M)).prod ↔
      CoxeterSystem.BraidEquivalent M v w := by
  refine ⟨fun h => ?_, fun h => h.prod_map_eq _ (ArtinGroup.prod_map_gen_braidWord M)⟩
  let e : B → (braidCon M).Quotient := fun i => (FreeMonoid.of i : FreeMonoid B)
  have hprod : ∀ ω : List B, (ω.map e).prod = (FreeMonoid.ofList ω : FreeMonoid B) := by
    intro ω
    induction ω with
    | nil => rfl
    | cons i ω ih => rw [List.map_cons, List.prod_cons, ih]; rfl
  have he : ∀ i j, ((CoxeterSystem.braidWord M i j).map e).prod =
      ((CoxeterSystem.braidWord M j i).map e).prod := fun i j => by
    rw [hprod, hprod]
    exact (Con.eq _).2 (.braidWord i j)
  let f : PosFrom (⟨1⟩ : Chambers cs) := ⟨⟨1⟩, 𝟙 _⟩
  have h1 : posAct f v = posAct f w := by
    refine posEmb_injective ?_
    rw [posEmb_posAct, posEmb_posAct, h]
  have h2 := congrArg (fun g : PosFrom (⟨1⟩ : Chambers cs) => eval cs e he g.hom) h1
  simp only [eval_posAct, hprod] at h2
  exact (Con.eq _).1 (by simpa [f] using h2)

/-- **Every element of an Artin group of finite type is a quotient of two positive words.** -/
theorem exists_eq_inv_mul_prod_gen [Finite W] (cs : CoxeterSystem M W) (a : ArtinGroup M) :
    ∃ v w : List B, a = (v.map (ArtinGroup.gen M)).prod⁻¹ * (w.map (ArtinGroup.gen M)).prod := by
  obtain ⟨E, t, h, e⟩ := exists_comp_eq_gmk (artinEquiv cs a).hom
  obtain ⟨v, hv⟩ := exists_prod_gen_eq_toArtin t
  obtain ⟨w, hw⟩ := exists_prod_gen_eq_toArtin h
  refine ⟨v, w, ?_⟩
  rw [hv, hw, ← e, toArtin_comp, inv_mul_cancel_left]
  exact ((artinEquiv cs).symm_apply_apply a).symm

/-! ### The lattice order -/

/-- The order on the Artin group is the divisibility: `a ≤ b` if and only if `b` is the product of
`a` with a positive word. By `GalFrom.instLattice`, it is a lattice order. -/
theorem artinEquiv_le_iff [Finite W] {a b : ArtinGroup M} :
    artinEquiv cs a ≤ artinEquiv cs b ↔
      ∃ ω : List B, a * (ω.map (ArtinGroup.gen M)).prod = b := by
  have hsymm : ∀ a, toArtin cs (artinEquiv cs a).hom = a := (artinEquiv cs).symm_apply_apply
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨ω, hω⟩ := exists_prod_gen_eq_toArtin (X := (artinEquiv cs a).target)
      (Y := (artinEquiv cs b).target) u
    have h1 := congrArg (toArtin cs) hu
    rw [toArtin_comp, hsymm, hsymm, ← hω] at h1
    exact ⟨ω, h1⟩
  · rintro ⟨ω, rfl⟩
    change _ ≤ act _ _
    rw [act_mul]
    change act _ a ≤ _
    generalize act (⟨⟨1⟩, 𝟙 _⟩ : GalFrom (⟨1⟩ : Chambers cs)) a = f
    induction ω generalizing f with
    | nil => simp
    | cons i ω ih =>
      rw [List.map_cons, List.prod_cons, act_mul, act_gen]
      exact le_trans ⟨geod f.target (nbr f.target i), rfl⟩ (ih _)

/-- The order on the Artin group is invariant under the multiplication on the left. -/
theorem artinEquiv_mul_le_mul_iff [Finite W] {a b c : ArtinGroup M} :
    artinEquiv cs (c * a) ≤ artinEquiv cs (c * b) ↔ artinEquiv cs a ≤ artinEquiv cs b := by
  simp only [artinEquiv_le_iff, mul_assoc, mul_right_inj]

/-- **Artin groups of finite type are torsion-free.** -/
theorem artin_eq_one_of_pow_eq_one [Finite W] (cs : CoxeterSystem M W) {c : ArtinGroup M} {n : ℕ}
    (hn : n ≠ 0) (hc : c ^ n = 1) : c = 1 := by
  obtain ⟨m, hm⟩ := GalFrom.exists_isGLB
    (S := Set.range fun k : Fin n => artinEquiv cs (c ^ k.1)) (Set.finite_range _)
    ⟨_, ⟨0, Nat.pos_of_ne_zero hn⟩, rfl⟩
  obtain ⟨a, rfl⟩ := (artinEquiv cs).surjective m
  have hlow : ∀ k : ℕ, artinEquiv cs a ≤ artinEquiv cs (c ^ k) := fun k => by
    refine hm.1 ⟨⟨k % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩, ?_⟩
    change artinEquiv cs (c ^ (k % n)) = _
    conv_rhs => rw [← Nat.div_add_mod k n, pow_add, pow_mul, hc, one_pow, one_mul]
  have hgreat : ∀ b, (∀ k : ℕ, artinEquiv cs b ≤ artinEquiv cs (c ^ k)) →
      artinEquiv cs b ≤ artinEquiv cs a := fun b hb => hm.2 (by rintro _ ⟨k, rfl⟩; exact hb k)
  have h1 : artinEquiv cs (c * a) ≤ artinEquiv cs a := hgreat _ fun k => by
    have h : c ^ k = c * c ^ (k + (n - 1)) := by
      rw [← pow_succ', add_assoc, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn), pow_add, hc, mul_one]
    rw [h, artinEquiv_mul_le_mul_iff]
    exact hlow _
  have h2 : artinEquiv cs (c⁻¹ * a) ≤ artinEquiv cs a := hgreat _ fun k => by
    rw [show c ^ k = c⁻¹ * c ^ (k + 1) by rw [pow_succ', inv_mul_cancel_left],
      artinEquiv_mul_le_mul_iff]
    exact hlow _
  have h3 := (artinEquiv_mul_le_mul_iff (cs := cs) (c := c)).2 h2
  rw [mul_inv_cancel_left] at h3
  exact mul_eq_right.1 ((artinEquiv cs).injective (le_antisymm h1 h3))

/-- Artin groups of finite type are torsion-free, in the form that commuting elements with the same
`n`-th power are equal. -/
theorem isMulTorsionFree_artinGroup [Finite W] (cs : CoxeterSystem M W) :
    IsMulTorsionFree (ArtinGroup M) where
  eq_of_pow_eq_pow_of_commute n hn a b hab h := by
    rw [← mul_inv_eq_one]
    exact artin_eq_one_of_pow_eq_one cs hn
      (by rw [hab.inv_right.mul_pow, inv_pow, h, mul_inv_cancel])

end Chambers

end TopComb.Gallery
