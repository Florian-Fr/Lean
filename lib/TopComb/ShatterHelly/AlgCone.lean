module

public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Module.Submodule.Bilinear
public import Mathlib.Tactic

/-!
# Mapping cones of linear forms and Koszul complexes

A graded complex here is a vector space with a differential `D`, submodules `G h j` of the
elements of homological degree `h` and internal degree `j`, and commuting operators, one for each
element of a space `L` of linear forms, that lower the internal degree by one. The Koszul complex
`kos ℓ t P` of the forms `ℓ 0, …, ℓ (t - 1)` is an iterated mapping cone. The file contains the
long exact sequence of a cone in elementary form, and its consequences:

* `Acyclic.cone` and `Acyclic.of_cone`, how vanishing of homology passes to a cone and, from the
  largest weight, back (Lemma on weights),
* `KosIso`, the order of the forms does not matter,
* `Acyclic.of_cone_homotopy`, a form that is homotopic to zero,
* `ExactSeq`, short exact sequences of Koszul complexes.
-/

@[expose] public section

namespace TopComb.ShatterHelly

universe u v w

/-- A complex with a homological degree, an internal degree, and commuting operators for the
linear forms in `L`. The operators lower the internal degree by one. The identities are required
only for elements of the spaces `G h j`. -/
structure GradedComplex (K : Type u) [Field K] (L : Type w) [AddCommGroup L] [Module K L] where
  /-- The underlying vector space. -/
  carrier : Type v
  [group : AddCommGroup carrier]
  [module : Module K carrier]
  /-- The elements of homological degree `h` and internal degree `j`. -/
  G : ℤ → ℤ → Submodule K carrier
  /-- The differential. -/
  D : carrier →ₗ[K] carrier
  /-- The action of the linear forms. -/
  act : L →ₗ[K] carrier →ₗ[K] carrier
  D_mem : ∀ {h j x}, x ∈ G h j → D x ∈ G (h - 1) j
  act_mem : ∀ {h j x} (l : L), x ∈ G h j → act l x ∈ G h (j - 1)
  D_D : ∀ {h j x}, x ∈ G h j → D (D x) = 0
  act_D : ∀ {h j x} (l : L), x ∈ G h j → act l (D x) = D (act l x)
  act_act : ∀ {h j x} (l m : L), x ∈ G h j → act l (act m x) = act m (act l x)

attribute [instance] GradedComplex.group GradedComplex.module

variable {K : Type u} [Field K] {L : Type w} [AddCommGroup L] [Module K L]

/-- The homology vanishes in homological degree `h` and internal degree `j`. -/
def GradedComplex.Acyclic (P : GradedComplex.{u, v, w} K L) (h j : ℤ) : Prop :=
  ∀ x ∈ P.G h j, P.D x = 0 → ∃ y ∈ P.G (h + 1) j, P.D y = x

/-- The mapping cone of the action of the form `l`. An element `(v, w)` has the component `v` of
Koszul degree zero and the component `w` of Koszul degree one. -/
def cone (l : L) (P : GradedComplex.{u, v, w} K L) : GradedComplex.{u, v, w} K L where
  carrier := P.carrier × P.carrier
  G h j := (P.G h j).prod (P.G (h + 1) (j - 1))
  D := (P.D.comp (LinearMap.fst K _ _)).prod
    ((P.act l).comp (LinearMap.fst K _ _) - P.D.comp (LinearMap.snd K _ _))
  act :=
    { toFun := fun m => (P.act m).prodMap (P.act m)
      map_add' := fun m m' => by ext <;> simp
      map_smul' := fun m m' => by ext <;> simp }
  D_mem := by
    rintro h j ⟨v, w⟩ ⟨hv, hw⟩
    refine ⟨P.D_mem hv, ?_⟩
    have h1 := P.act_mem l hv
    have h2 := P.D_mem hw
    rw [show h + 1 - 1 = h by ring] at h2
    change P.act l v - P.D w ∈ P.G (h - 1 + 1) (j - 1)
    rw [show h - 1 + 1 = h by ring]
    exact sub_mem h1 h2
  act_mem := by
    rintro h j ⟨v, w⟩ m ⟨hv, hw⟩
    exact ⟨P.act_mem m hv, P.act_mem m hw⟩
  D_D := by
    rintro h j ⟨v, w⟩ ⟨hv, hw⟩
    have h1 := P.D_D hv
    have h2 := P.D_D hw
    have h3 := P.act_D l hv
    change (P.D (P.D v), P.act l (P.D v) - P.D (P.act l v - P.D w)) = 0
    simp [h1, h2, h3]
  act_D := by
    rintro h j ⟨v, w⟩ m ⟨hv, hw⟩
    have h1 := P.act_D m hv
    have h2 := P.act_D m hw
    have h3 := P.act_act m l hv
    change (P.act m (P.D v), P.act m (P.act l v - P.D w)) =
      (P.D (P.act m v), P.act l (P.act m v) - P.D (P.act m w))
    simp [h1, h2, h3]
  act_act := by
    rintro h j ⟨v, w⟩ m m' ⟨hv, hw⟩
    have h1 := P.act_act m m' hv
    have h2 := P.act_act m m' hw
    change (P.act m (P.act m' v), P.act m (P.act m' w)) = (P.act m' (P.act m v), _)
    rw [h1, h2]
    rfl

section ConeApi

variable (l : L) (P : GradedComplex.{u, v, w} K L)

theorem cone_D (v w : P.carrier) :
    (cone l P).D ((v, w) : P.carrier × P.carrier) =
      ((P.D v, P.act l v - P.D w) : P.carrier × P.carrier) := rfl

theorem cone_act (m : L) (v w : P.carrier) :
    (cone l P).act m ((v, w) : P.carrier × P.carrier) =
      ((P.act m v, P.act m w) : P.carrier × P.carrier) := rfl

theorem mem_cone {h j : ℤ} {v w : P.carrier} :
    (show (cone l P).carrier from (v, w)) ∈ (cone l P).G h j ↔
      v ∈ P.G h j ∧ w ∈ P.G (h + 1) (j - 1) := Iff.rfl

end ConeApi

namespace GradedComplex

variable {P Q : GradedComplex.{u, v, w} K L} {l : L} {h j : ℤ}

theorem Acyclic.congr {h' j' : ℤ} (H : P.Acyclic h j) (e : h = h') (e' : j = j') :
    P.Acyclic h' j' := by subst e; subst e'; exact H

/-- If the homology vanishes in the two degrees next to the cone, then so does that of the
cone. -/
theorem Acyclic.cone (H : P.Acyclic h j) (H' : P.Acyclic (h + 1) (j - 1)) :
    (cone l P).Acyclic h j := by
  rintro ⟨v, w⟩ ⟨hv, hw⟩ hD
  rw [cone_D] at hD
  obtain ⟨h1, h2⟩ := Prod.mk.inj hD
  obtain ⟨y, hy, rfl⟩ := H v hv h1
  have h3 := P.act_D l hy
  rw [h3] at h2
  have hz : P.act l y - w ∈ P.G (h + 1) (j - 1) := sub_mem (P.act_mem l hy) hw
  obtain ⟨u, hu, hu'⟩ := H' _ hz (by rw [map_sub]; exact h2)
  exact ⟨(y, u), ⟨hy, hu⟩, by rw [cone_D, hu', sub_sub_cancel]⟩

/-- If the homology of the cone vanishes in degree `(h, j)` and that of `P` vanishes in degree
`(h + 1, j)`, then that of `P` vanishes in degree `(h + 1, j - 1)`. -/
theorem Acyclic.of_cone (H : (ShatterHelly.cone l P).Acyclic h j) (H' : P.Acyclic (h + 1) j) :
    P.Acyclic (h + 1) (j - 1) := by
  intro x hx hD
  obtain ⟨⟨v, w⟩, ⟨hv, hw⟩, hvw⟩ := H (0, x) ⟨zero_mem _, hx⟩ (by
    rw [cone_D, hD, map_zero, map_zero, sub_zero]
    rfl)
  rw [cone_D] at hvw
  obtain ⟨h1, h2⟩ := Prod.mk.inj hvw
  obtain ⟨y, hy, rfl⟩ := H' v hv h1
  refine ⟨P.act l y - w, sub_mem (P.act_mem l hy) hw, ?_⟩
  rw [map_sub, ← P.act_D l hy, h2]

/-- The operator of the form `l` is homotopic to zero by a homotopy that commutes with all
forms. -/
def NullHomotopic (P : GradedComplex.{u, v, w} K L) (l : L) : Prop :=
  ∃ H : P.carrier →ₗ[K] P.carrier,
    (∀ {h j x}, x ∈ P.G h j → H x ∈ P.G (h + 1) (j - 1)) ∧
    (∀ {h j x} (m : L), x ∈ P.G h j → H (P.act m x) = P.act m (H x)) ∧
    ∀ {h j x}, x ∈ P.G h j → P.act l x = P.D (H x) + H (P.D x)

theorem NullHomotopic.cone (m : L) (N : P.NullHomotopic l) :
    (ShatterHelly.cone m P).NullHomotopic l := by
  obtain ⟨H, h1, h2, h3⟩ := N
  refine ⟨(H.prodMap (-H) : P.carrier × P.carrier →ₗ[K] P.carrier × P.carrier), ?_, ?_, ?_⟩
  · rintro h j ⟨v, w⟩ ⟨hv, hw⟩
    exact ⟨h1 hv, neg_mem (h1 hw)⟩
  · rintro h j ⟨v, w⟩ m' ⟨hv, hw⟩
    change (H (P.act m' v), -H (P.act m' w)) = (P.act m' (H v), P.act m' (-H w))
    rw [h2 m' hv, h2 m' hw, map_neg]
  · rintro h j ⟨v, w⟩ ⟨hv, hw⟩
    change (P.act l v, P.act l w) =
      (P.D (H v) + H (P.D v), P.act m (H v) - P.D (-H w) + -H (P.act m v - P.D w))
    rw [h3 hv, h3 hw, map_neg, map_sub, h2 m hv]
    congr 1
    abel

/-- In a cone the form of the cone is homotopic to zero. -/
theorem nullHomotopic_cone (l : L) (P : GradedComplex.{u, v, w} K L) :
    (ShatterHelly.cone l P).NullHomotopic l := by
  refine ⟨(LinearMap.prod (LinearMap.snd K _ _) 0 :
    P.carrier × P.carrier →ₗ[K] P.carrier × P.carrier), ?_, ?_, ?_⟩
  · rintro h j ⟨v, w⟩ ⟨hv, hw⟩
    exact ⟨hw, zero_mem _⟩
  · rintro h j ⟨v, w⟩ m' ⟨hv, hw⟩
    change (P.act m' w, 0) = (P.act m' w, P.act m' 0)
    rw [map_zero]
  · rintro h j ⟨v, w⟩ ⟨hv, hw⟩
    change (P.act l v, P.act l w) =
      (P.D w + (P.act l v - P.D w), P.act l w - P.D 0 + 0)
    rw [map_zero]
    congr 1 <;> abel

theorem NullHomotopic.add {l m : L} (N : P.NullHomotopic l) (N' : P.NullHomotopic m) :
    P.NullHomotopic (l + m) := by
  obtain ⟨H, h1, h2, h3⟩ := N
  obtain ⟨H', h1', h2', h3'⟩ := N'
  refine ⟨H + H', fun hx => add_mem (h1 hx) (h1' hx), fun m hx => ?_, fun hx => ?_⟩
  · simp [h2 m hx, h2' m hx]
  · simp only [map_add, LinearMap.add_apply, h3 hx, h3' hx]
    abel

theorem NullHomotopic.smul {l : L} (c : K) (N : P.NullHomotopic l) :
    P.NullHomotopic (c • l) := by
  obtain ⟨H, h1, h2, h3⟩ := N
  refine ⟨c • H, fun hx => Submodule.smul_mem _ _ (h1 hx), fun m hx => ?_, fun hx => ?_⟩
  · simp [h2 m hx]
  · simp only [map_smul, LinearMap.smul_apply, h3 hx, smul_add]

theorem nullHomotopic_of_act_eq_zero (H : ∀ {h j x}, x ∈ P.G h j → P.act l x = 0) :
    P.NullHomotopic l :=
  ⟨0, fun _ => zero_mem _, fun _ _ => by simp, fun hx => by simp [H hx]⟩

theorem NullHomotopic.sum {ι : Type*} {s : Finset ι} {f : ι → L}
    (N : ∀ i ∈ s, P.NullHomotopic (f i)) : P.NullHomotopic (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact nullHomotopic_of_act_eq_zero fun _ => by simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (N i (Finset.mem_insert_self _ _)).add
      (ih fun k hk => N k (Finset.mem_insert_of_mem hk))

theorem NullHomotopic.congr {l m : L} (N : P.NullHomotopic l)
    (e : ∀ {h j x}, x ∈ P.G h j → P.act m x = P.act l x) : P.NullHomotopic m := by
  obtain ⟨H, h1, h2, h3⟩ := N
  exact ⟨H, h1, h2, fun hx => (e hx).trans (h3 hx)⟩

/-- If the form `l` is homotopic to zero, then the homology of `P` in degree `(h + 1, j - 1)`
is contained in that of the cone in degree `(h, j)`. -/
theorem Acyclic.of_cone_homotopy (H : (ShatterHelly.cone l P).Acyclic h j)
    (N : P.NullHomotopic l) : P.Acyclic (h + 1) (j - 1) := by
  obtain ⟨T, h1, -, h3⟩ := N
  intro x hx hD
  obtain ⟨⟨v, w⟩, ⟨hv, hw⟩, hvw⟩ := H (0, x) ⟨zero_mem _, hx⟩ (by
    rw [cone_D, hD, map_zero, map_zero, sub_zero]
    rfl)
  rw [cone_D] at hvw
  obtain ⟨h4, h5⟩ := Prod.mk.inj hvw
  refine ⟨T v - w, sub_mem (h1 hv) hw, ?_⟩
  rw [map_sub, ← h5, h3 hv, h4, map_zero, add_zero]

end GradedComplex

/-- An isomorphism of graded complexes that commutes with the linear forms. -/
structure KosIso (P Q : GradedComplex.{u, v, w} K L) where
  /-- The underlying linear equivalence. -/
  e : P.carrier ≃ₗ[K] Q.carrier
  mem_iff : ∀ {h j x}, e x ∈ Q.G h j ↔ x ∈ P.G h j
  D_e : ∀ x, Q.D (e x) = e (P.D x)
  act_e : ∀ (l : L) x, Q.act l (e x) = e (P.act l x)

namespace KosIso

variable {P Q R : GradedComplex.{u, v, w} K L}

/-- The identity. -/
def refl (P : GradedComplex.{u, v, w} K L) : KosIso P P :=
  ⟨LinearEquiv.refl K _, Iff.rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- The composite of two isomorphisms. -/
def trans (f : KosIso P Q) (g : KosIso Q R) : KosIso P R where
  e := f.e.trans g.e
  mem_iff := g.mem_iff.trans f.mem_iff
  D_e x := by simp [g.D_e, f.D_e]
  act_e l x := by simp [g.act_e, f.act_e]

/-- The cone of an isomorphism. -/
def cone (l : L) (f : KosIso P Q) : KosIso (cone l P) (cone l Q) where
  e := (f.e.prodCongr f.e : (P.carrier × P.carrier) ≃ₗ[K] Q.carrier × Q.carrier)
  mem_iff := by
    rintro h j ⟨v, w⟩
    exact and_congr f.mem_iff f.mem_iff
  D_e := by
    rintro ⟨v, w⟩
    change (Q.D (f.e v), Q.act l (f.e v) - Q.D (f.e w)) =
      (f.e (P.D v), f.e (P.act l v - P.D w))
    rw [f.D_e, f.D_e, f.act_e, map_sub]
  act_e := by
    rintro m ⟨v, w⟩
    change (Q.act m (f.e v), Q.act m (f.e w)) = (f.e (P.act m v), f.e (P.act m w))
    rw [f.act_e, f.act_e]

/-- The order of two forms in an iterated cone does not matter. -/
def swap (l m : L) (P : GradedComplex.{u, v, w} K L) :
    KosIso (ShatterHelly.cone l (ShatterHelly.cone m P))
      (ShatterHelly.cone m (ShatterHelly.cone l P)) where
  e :=
    { toFun := fun x : (P.carrier × P.carrier) × P.carrier × P.carrier =>
        (((x.1.1, x.2.1), (x.1.2, -x.2.2)) : (P.carrier × P.carrier) × P.carrier × P.carrier)
      invFun := fun x : (P.carrier × P.carrier) × P.carrier × P.carrier =>
        (((x.1.1, x.2.1), (x.1.2, -x.2.2)) : (P.carrier × P.carrier) × P.carrier × P.carrier)
      map_add' := by
        rintro ⟨⟨a, b⟩, c, d⟩ ⟨⟨a', b'⟩, c', d'⟩
        change (((a + a', c + c'), (b + b', -(d + d'))) :
          (P.carrier × P.carrier) × P.carrier × P.carrier) =
          ((a + a', c + c'), (b + b', -d + -d'))
        rw [neg_add]
      map_smul' := by
        rintro r ⟨⟨a, b⟩, c, d⟩
        change (((r • a, r • c), (r • b, -(r • d))) :
          (P.carrier × P.carrier) × P.carrier × P.carrier) =
          ((r • a, r • c), (r • b, r • -d))
        rw [smul_neg]
      left_inv := by
        rintro ⟨⟨a, b⟩, c, d⟩
        change (((a, b), (c, - -d)) : (P.carrier × P.carrier) × P.carrier × P.carrier) = _
        rw [neg_neg]
        rfl
      right_inv := by
        rintro ⟨⟨a, b⟩, c, d⟩
        change (((a, b), (c, - -d)) : (P.carrier × P.carrier) × P.carrier × P.carrier) = _
        rw [neg_neg]
        rfl }
  mem_iff := by
    rintro h j ⟨⟨a, b⟩, c, d⟩
    change ((a ∈ P.G h j ∧ c ∈ P.G (h + 1) (j - 1)) ∧
      (b ∈ P.G (h + 1) (j - 1) ∧ -d ∈ P.G (h + 1 + 1) (j - 1 - 1))) ↔
      ((a ∈ P.G h j ∧ b ∈ P.G (h + 1) (j - 1)) ∧
      (c ∈ P.G (h + 1) (j - 1) ∧ d ∈ P.G (h + 1 + 1) (j - 1 - 1)))
    rw [neg_mem_iff]
    tauto
  D_e := by
    rintro ⟨⟨a, b⟩, c, d⟩
    change (((P.D a, P.act l a - P.D c),
      (P.act m a - P.D b, P.act m c - (P.act l b - P.D (-d)))) :
        (P.carrier × P.carrier) × P.carrier × P.carrier) =
      ((P.D a, P.act l a - P.D c), (P.act m a - P.D b, -(P.act l b - (P.act m c - P.D d))))
    rw [map_neg]
    congr 2
    abel
  act_e := by
    rintro r ⟨⟨a, b⟩, c, d⟩
    change (((P.act r a, P.act r c), (P.act r b, P.act r (-d))) :
        (P.carrier × P.carrier) × P.carrier × P.carrier) =
      ((P.act r a, P.act r c), (P.act r b, -P.act r d))
    rw [map_neg]

theorem acyclic (f : KosIso P Q) {h j : ℤ} (H : P.Acyclic h j) : Q.Acyclic h j := by
  intro x hx hD
  obtain ⟨x, rfl⟩ := f.e.surjective x
  obtain ⟨y, hy, hy'⟩ := H x (f.mem_iff.mp hx) (f.e.injective (by rw [← f.D_e, hD, map_zero]))
  exact ⟨f.e y, f.mem_iff.mpr hy, by rw [f.D_e, hy']⟩

end KosIso

/-- The Koszul complex of the forms `l 0, …, l (t - 1)`, built up by one form at a time. -/
def kos (l : ℕ → L) : ℕ → GradedComplex.{u, v, w} K L → GradedComplex.{u, v, w} K L
  | 0, P => P
  | t + 1, P => cone (l t) (kos l t P)

/-- A cone can be moved inside a Koszul complex. -/
def KosIso.coneKos (m : L) (l : ℕ → L) (P : GradedComplex.{u, v, w} K L) :
    ∀ t, KosIso (ShatterHelly.cone m (kos l t P)) (kos l t (ShatterHelly.cone m P))
  | 0 => KosIso.refl _
  | t + 1 => (KosIso.swap m (l t) (kos l t P)).trans ((KosIso.coneKos m l P t).cone (l t))

/-- Two families of forms can be interchanged. -/
def KosIso.kosKos (m : ℕ → L) (l : ℕ → L) (P : GradedComplex.{u, v, w} K L) (t : ℕ) :
    ∀ s, KosIso (kos m s (kos l t P)) (kos l t (kos m s P))
  | 0 => KosIso.refl _
  | s + 1 => ((KosIso.kosKos m l P t s).cone (m s)).trans (KosIso.coneKos (m s) l (kos m s P) t)

/-- A short exact sequence `P' → P → P''` of graded complexes, in the form in which it is used:
exactness is required for the elements of the graded pieces. -/
structure ExactSeq (P' P P'' : GradedComplex.{u, v, w} K L) where
  /-- The inclusion. -/
  i : P'.carrier →ₗ[K] P.carrier
  /-- The projection. -/
  p : P.carrier →ₗ[K] P''.carrier
  i_mem : ∀ {h j x}, x ∈ P'.G h j → i x ∈ P.G h j
  p_mem : ∀ {h j x}, x ∈ P.G h j → p x ∈ P''.G h j
  i_D : ∀ {h j x}, x ∈ P'.G h j → i (P'.D x) = P.D (i x)
  p_D : ∀ {h j x}, x ∈ P.G h j → p (P.D x) = P''.D (p x)
  i_act : ∀ {h j x} (l : L), x ∈ P'.G h j → i (P'.act l x) = P.act l (i x)
  p_act : ∀ {h j x} (l : L), x ∈ P.G h j → p (P.act l x) = P''.act l (p x)
  i_inj : ∀ {h j x}, x ∈ P'.G h j → i x = 0 → x = 0
  exact : ∀ {h j x}, x ∈ P.G h j → p x = 0 → ∃ y ∈ P'.G h j, i y = x
  surj : ∀ {h j x}, x ∈ P''.G h j → ∃ y ∈ P.G h j, p y = x

namespace ExactSeq

variable {P' P P'' : GradedComplex.{u, v, w} K L}

/-- The sequence of cones. -/
def cone (l : L) (s : ExactSeq P' P P'') : ExactSeq (cone l P') (cone l P) (cone l P'') where
  i := (s.i.prodMap s.i : P'.carrier × P'.carrier →ₗ[K] P.carrier × P.carrier)
  p := (s.p.prodMap s.p : P.carrier × P.carrier →ₗ[K] P''.carrier × P''.carrier)
  i_mem := by
    rintro h j ⟨v, w⟩ ⟨hv, hw⟩
    exact ⟨s.i_mem hv, s.i_mem hw⟩
  p_mem := by
    rintro h j ⟨v, w⟩ ⟨hv, hw⟩
    exact ⟨s.p_mem hv, s.p_mem hw⟩
  i_D := by
    rintro h j ⟨v, w⟩ ⟨hv, hw⟩
    change (s.i (P'.D v), s.i (P'.act l v - P'.D w)) = (P.D (s.i v), P.act l (s.i v) - P.D (s.i w))
    rw [map_sub, s.i_D hv, s.i_D hw, s.i_act l hv]
  p_D := by
    rintro h j ⟨v, w⟩ ⟨hv, hw⟩
    change (s.p (P.D v), s.p (P.act l v - P.D w)) =
      (P''.D (s.p v), P''.act l (s.p v) - P''.D (s.p w))
    rw [map_sub, s.p_D hv, s.p_D hw, s.p_act l hv]
  i_act := by
    rintro h j ⟨v, w⟩ m ⟨hv, hw⟩
    change (s.i (P'.act m v), s.i (P'.act m w)) = (P.act m (s.i v), P.act m (s.i w))
    rw [s.i_act m hv, s.i_act m hw]
  p_act := by
    rintro h j ⟨v, w⟩ m ⟨hv, hw⟩
    change (s.p (P.act m v), s.p (P.act m w)) = (P''.act m (s.p v), P''.act m (s.p w))
    rw [s.p_act m hv, s.p_act m hw]
  i_inj := by
    rintro h j ⟨v, w⟩ ⟨hv, hw⟩ e
    obtain ⟨e1, e2⟩ := Prod.mk.inj (show (s.i v, s.i w) = (0, 0) from e)
    have e3 := s.i_inj hv e1
    have e4 := s.i_inj hw e2
    exact Prod.ext e3 e4
  exact := by
    rintro h j ⟨v, w⟩ ⟨hv, hw⟩ e
    obtain ⟨e1, e2⟩ := Prod.mk.inj (show (s.p v, s.p w) = (0, 0) from e)
    obtain ⟨a, ha, rfl⟩ := s.exact hv e1
    obtain ⟨b, hb, rfl⟩ := s.exact hw e2
    exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
  surj := by
    rintro h j ⟨v, w⟩ ⟨hv, hw⟩
    obtain ⟨a, ha, rfl⟩ := s.surj hv
    obtain ⟨b, hb, rfl⟩ := s.surj hw
    exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩

/-- The sequence of Koszul complexes. -/
def kos (l : ℕ → L) (s : ExactSeq P' P P'') :
    ∀ t, ExactSeq (kos l t P') (kos l t P) (kos l t P'')
  | 0 => s
  | t + 1 => (s.kos l t).cone (l t)

/-- If the homology of the outer terms vanishes in some degree, then so does that of the middle
term. -/
theorem acyclic (s : ExactSeq P' P P'') {h j : ℤ} (H' : P'.Acyclic h j) (H'' : P''.Acyclic h j) :
    P.Acyclic h j := by
  intro x hx hD
  obtain ⟨y, hy, hy'⟩ := H'' (s.p x) (s.p_mem hx) (by rw [← s.p_D hx, hD, map_zero])
  obtain ⟨y, hyP, rfl⟩ := s.surj hy
  rw [← s.p_D hyP] at hy'
  have hDy : P.D y ∈ P.G h j := by
    have := P.D_mem hyP
    rwa [add_sub_cancel_right] at this
  obtain ⟨u, hu, hu'⟩ := s.exact (sub_mem hx hDy) (by rw [map_sub, hy', sub_self])
  have h1 : P'.D u = 0 := by
    apply s.i_inj (P'.D_mem hu)
    rw [s.i_D hu, hu', map_sub, hD, P.D_D hyP, sub_zero]
  obtain ⟨r, hr, rfl⟩ := H' u hu h1
  refine ⟨s.i r + y, add_mem (s.i_mem hr) hyP, ?_⟩
  rw [map_add, ← s.i_D hr, hu', sub_add_cancel]

end ExactSeq

namespace GradedComplex

variable {P : GradedComplex.{u, v, w} K L}

/-- Vanishing in all weights greater than `d` is inherited by Koszul complexes. -/
theorem acyclic_kos_weight (l : ℕ → L) {d : ℤ} (H : ∀ h j, d < h + j → P.Acyclic h j) :
    ∀ t h j, d < h + j → (kos l t P).Acyclic h j
  | 0, h, j, hd => H h j hd
  | t + 1, h, j, hd => (acyclic_kos_weight l H t h j hd).cone
      (acyclic_kos_weight l H t (h + 1) (j - 1) (by omega))

/-- Vanishing in all homological degrees at least `d` is inherited by Koszul complexes. -/
theorem acyclic_kos_degree (l : ℕ → L) {d : ℤ} (H : ∀ h j, d ≤ h → P.Acyclic h j) :
    ∀ t h j, d ≤ h → (kos l t P).Acyclic h j
  | 0, h, j, hd => H h j hd
  | t + 1, h, j, hd => (acyclic_kos_degree l H t h j hd).cone
      (acyclic_kos_degree l H t (h + 1) (j - 1) (by omega))

/-- Each form raises a bound on the internal degree by at most one. -/
theorem acyclic_kos_internal (l : ℕ → L) {s : ℤ} (H : ∀ h j, s < j → P.Acyclic h j) :
    ∀ t : ℕ, ∀ h j, s + t < j → (kos l t P).Acyclic h j
  | 0, h, j, hd => H h j (by push_cast at hd; omega)
  | t + 1, h, j, hd => (acyclic_kos_internal l H t h j (by push_cast at hd; omega)).cone
      (acyclic_kos_internal l H t (h + 1) (j - 1) (by push_cast at hd; omega))

/-- The largest weight of a cone is at least that of the complex: if the weights of `P` are
bounded and those of the cone are at most `d`, then those of `P` are at most `d`. -/
theorem acyclic_of_cone_weight {l : L} {d : ℤ} {w : ℕ}
    (B : ∀ h j, d + w < h + j → P.Acyclic h j)
    (H : ∀ h j, d < h + j → (cone l P).Acyclic h j) :
    ∀ h j, d < h + j → P.Acyclic h j := by
  induction w with
  | zero => exact fun h j hd => B h j (by push_cast; omega)
  | succ w ih =>
    refine ih fun h j hd => ?_
    have h1 : (cone l P).Acyclic (h - 1) (j + 1) := H _ _ (by omega)
    exact (h1.of_cone (B _ _ (by push_cast; omega))).congr (by ring) (by ring)

/-- The same statement for the Koszul complex of several forms. -/
theorem acyclic_of_kos_weight (l : ℕ → L) {d : ℤ} {w : ℕ}
    (B : ∀ h j, d + w < h + j → P.Acyclic h j) :
    ∀ t, (∀ h j, d < h + j → (kos l t P).Acyclic h j) → ∀ h j, d < h + j → P.Acyclic h j
  | 0, H => H
  | t + 1, H => acyclic_of_kos_weight l B t
      (acyclic_of_cone_weight (acyclic_kos_weight l B t) H)

theorem NullHomotopic.kos {m : L} (N : P.NullHomotopic m) (l : ℕ → L) :
    ∀ t, (ShatterHelly.kos l t P).NullHomotopic m
  | 0 => N
  | t + 1 => (N.kos l t).cone (l t)

/-- In a Koszul complex each of its forms is homotopic to zero. -/
theorem nullHomotopic_kos (l : ℕ → L) (P : GradedComplex.{u, v, w} K L) {s : ℕ} :
    ∀ {t : ℕ}, s < t → (ShatterHelly.kos l t P).NullHomotopic (l s)
  | t + 1, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · exact (nullHomotopic_kos l P h).cone (l t)
    · exact nullHomotopic_cone _ _

/-- If all forms of a Koszul complex are homotopic to zero, then a bound on the internal degree
improves by one for each form when they are removed. -/
theorem acyclic_of_kos_homotopy (l : ℕ → L) {s : ℤ} :
    ∀ t : ℕ, (∀ k < t, P.NullHomotopic (l k)) →
      (∀ h j, s + t < j → (ShatterHelly.kos l t P).Acyclic h j) → ∀ h j, s < j → P.Acyclic h j
  | 0, _, H => fun h j hj => H h j (by push_cast; omega)
  | t + 1, N, H => acyclic_of_kos_homotopy l t (fun k hk => N k (by omega)) fun h j hj =>
      (((H (h - 1) (j + 1) (by push_cast; omega)).of_cone_homotopy
        ((N t (by omega)).kos l t))).congr (by ring) (by ring)

end GradedComplex

end TopComb.ShatterHelly
