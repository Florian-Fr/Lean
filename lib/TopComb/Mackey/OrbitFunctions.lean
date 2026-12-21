module

public import TopComb.Mackey.Basic
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.FintypeCat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.BigOperators

/-!
# The Mackey functor of functions on orbits

T. tom Dieck, *Transformation Groups*, de Gruyter 1987, II (9.8), p. 165, and Exercise
II (9.16.3). For an abelian group `K` and a finite `G`-set `S`, `M(S) = Abb(S/G, K)` is the group
of functions on the orbits of `S`. For `f : S → T`:

* `f_* a (D) = Σ {a(C) | C ∈ S/G, f C = D}` (`OrbitFunction.push`);
* `f^* b (C) = (|C| / |f C|) b(f C)` (`OrbitFunction.pull`); the quotient is a natural number:
  every fibre of `C → f C` has `|C| / |f C|` points (`OrbitFunction.fiberCard_mul_card`).

These are first set up for finite `G`-sets as types with an action and equivariant maps
(`S →[G] T`); the Mackey axiom (9.2) is `OrbitFunction.push_pull_of_isPullback` for squares that
are pullbacks of sets, and additivity (9.3) is `OrbitFunction.bijective_pull_pull`.
`MackeyFunctor.orbitFunctions G K` is the Mackey functor on `Action FintypeCat G`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction

namespace TopComb

universe u v w

namespace OrbitFunction

variable {G : Type*} [Group G]

section Orbits

variable {S T V : Type*} [MulAction G S] [MulAction G T] [MulAction G V]

/-- The orbit of a point, as a point of the orbit space. -/
abbrev mk (s : S) : orbitRel.Quotient G S :=
  Quotient.mk (orbitRel G S) s

theorem mk_eq_mk_iff {s s' : S} : mk (G := G) s = mk s' ↔ ∃ g : G, g • s' = s :=
  Quotient.eq (r := orbitRel G S)

@[simp]
theorem mk_smul (g : G) (s : S) : mk (G := G) (g • s) = mk s :=
  mk_eq_mk_iff.2 ⟨g, rfl⟩

theorem mk_out (C : orbitRel.Quotient G S) : mk (G := G) C.out = C :=
  Quotient.out_eq C

/-- The map of orbit spaces induced by an equivariant map. -/
def map (f : S →[G] T) : orbitRel.Quotient G S → orbitRel.Quotient G T :=
  Quotient.map f fun _ _ h => by
    obtain ⟨g, hg⟩ := h
    exact ⟨g, by rw [← hg, map_smul]⟩

@[simp]
theorem map_mk (f : S →[G] T) (s : S) : map f (mk s) = mk (f s) :=
  rfl

theorem map_id (C : orbitRel.Quotient G S) : map (MulActionHom.id G) C = C := by
  induction C using Quotient.inductionOn with
  | h s => rfl

theorem map_comp (f : S →[G] T) (g : T →[G] V) (C : orbitRel.Quotient G S) :
    map (g.comp f) C = map g (map f C) := by
  induction C using Quotient.inductionOn with
  | h s => rfl

theorem map_injective {f : S →[G] T} (hf : Function.Injective f) : Function.Injective (map f) := by
  intro C C' h
  induction C using Quotient.inductionOn with
  | h s =>
  induction C' using Quotient.inductionOn with
  | h s' =>
    obtain ⟨g, hg⟩ := mk_eq_mk_iff.1 h
    exact mk_eq_mk_iff.2 ⟨g, hf (by rw [map_smul]; exact hg)⟩

open scoped Classical in
/-- The number `|C|` of points of an orbit. -/
def card [Fintype S] (C : orbitRel.Quotient G S) : ℕ :=
  (Finset.univ.filter fun s : S => mk s = C).card

open scoped Classical in
/-- The number of points of the orbit `C` over the point `t`. -/
def fiberCard [Fintype S] (f : S →[G] T) (C : orbitRel.Quotient G S) (t : T) : ℕ :=
  (Finset.univ.filter fun s : S => mk s = C ∧ f s = t).card

variable [Fintype S]

theorem card_pos (C : orbitRel.Quotient G S) : 0 < card C := by
  classical
  refine Finset.card_pos.2 ⟨C.out, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  convert mk_out C

theorem fiberCard_smul (f : S →[G] T) (C : orbitRel.Quotient G S) (g : G) (t : T) :
    fiberCard f C (g • t) = fiberCard f C t := by
  classical
  unfold fiberCard
  refine Finset.card_nbij' (g⁻¹ • ·) (g • ·) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hs ⊢
    refine ⟨by rw [mk_smul]; exact hs.1, ?_⟩
    rw [map_smul, hs.2, inv_smul_smul]
  · intro s hs
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hs ⊢
    exact ⟨by rw [mk_smul]; exact hs.1, by rw [map_smul, hs.2]⟩
  · intro s _
    simp
  · intro s _
    simp

/-- **The fibres of `C → f C` have `|C| / |f C|` points**: for every `t` in the orbit `f C`,
`|C ∩ f⁻¹(t)| · |f C| = |C|`. -/
theorem fiberCard_mul_card [Fintype T] (f : S →[G] T) (C : orbitRel.Quotient G S) {t : T}
    (ht : mk t = map f C) : fiberCard f C t * card (map f C) = card C := by
  classical
  have key : ∀ t' : T, mk t' = map f C → fiberCard f C t' = fiberCard f C t := by
    intro t' ht'
    obtain ⟨g, hg⟩ := mk_eq_mk_iff.1 (ht'.trans ht.symm)
    rw [← hg, fiberCard_smul]
  have hmaps : Set.MapsTo f ↑(Finset.univ.filter fun s : S => mk s = C)
      ↑(Finset.univ.filter fun t' : T => mk t' = map f C) := by
    intro s hs
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hs ⊢
    rw [← hs]
    rfl
  unfold card
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  rw [Finset.sum_congr rfl fun t' ht' => (show
    (Finset.filter (fun s => f s = t') (Finset.univ.filter fun s : S => mk s = C)).card =
      fiberCard f C t from by
        rw [Finset.filter_filter, ← key t' (Finset.mem_filter.1 ht').2]
        rfl)]
  rw [Finset.sum_const, smul_eq_mul, mul_comm]

theorem card_map_dvd [Fintype T] (f : S →[G] T) (C : orbitRel.Quotient G S) :
    card (map f C) ∣ card C :=
  ⟨fiberCard f C (map f C).out, by
    rw [mul_comm, fiberCard_mul_card f C (mk_out _)]⟩

theorem card_div_card_map [Fintype T] (f : S →[G] T) (C : orbitRel.Quotient G S) {t : T}
    (ht : mk t = map f C) : card C / card (map f C) = fiberCard f C t := by
  rw [← fiberCard_mul_card f C ht, Nat.mul_div_cancel _ (card_pos _)]

theorem card_map_of_injective [Fintype T] {f : S →[G] T} (hf : Function.Injective f)
    (C : orbitRel.Quotient G S) : card (map f C) = card C := by
  classical
  have h1 : fiberCard f C (f C.out) = 1 := by
    unfold fiberCard
    rw [Finset.card_eq_one]
    refine ⟨C.out, Finset.ext fun s => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun h => hf h.2, fun h => ⟨h ▸ mk_out C, h ▸ rfl⟩⟩
  have := fiberCard_mul_card f C (t := f C.out) (by rw [← map_mk, mk_out])
  rwa [h1, one_mul] at this

end Orbits

section Functions

variable {S T U V : Type*} [MulAction G S] [MulAction G T] [MulAction G U] [MulAction G V]
  [Fintype S] [Fintype T] [Fintype U] [Fintype V] (K : Type*) [AddCommGroup K]

open scoped Classical in
/-- **`f_*`** (tom Dieck, (9.8)): `f_* a (D) = Σ {a(C) | f C = D}`. -/
def push (f : S →[G] T) : (orbitRel.Quotient G S → K) →+ (orbitRel.Quotient G T → K) where
  toFun a D := ∑ C ∈ Finset.univ.filter fun C => map f C = D, a C
  map_zero' := by
    funext D
    simp
  map_add' a b := by
    funext D
    simp [Finset.sum_add_distrib]

/-- **`f^*`** (tom Dieck, (9.8)): `f^* b (C) = (|C| / |f C|) b(f C)`. -/
def pull (f : S →[G] T) : (orbitRel.Quotient G T → K) →+ (orbitRel.Quotient G S → K) where
  toFun b C := (card C / card (map f C)) • b (map f C)
  map_zero' := by
    funext C
    simp
  map_add' a b := by
    funext C
    simp [smul_add]

variable {K}

omit [Fintype T] in
open scoped Classical in
theorem push_apply (f : S →[G] T) (a : orbitRel.Quotient G S → K) (D : orbitRel.Quotient G T) :
    push K f a D = ∑ C ∈ Finset.univ.filter (fun C => map f C = D), a C :=
  rfl

theorem pull_apply (f : S →[G] T) (b : orbitRel.Quotient G T → K) (C : orbitRel.Quotient G S) :
    pull K f b C = (card C / card (map f C)) • b (map f C) :=
  rfl

theorem push_id : push K (MulActionHom.id G : S →[G] S) = AddMonoidHom.id _ := by
  classical
  refine AddMonoidHom.ext fun a => funext fun D => ?_
  rw [push_apply, AddMonoidHom.id_apply]
  simp only [map_id, Finset.sum_filter, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [Fintype V] in
theorem push_comp (f : S →[G] T) (g : T →[G] V) :
    push K (g.comp f) = (push K g).comp (push K f) := by
  classical
  refine AddMonoidHom.ext fun a => funext fun E => ?_
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, push_apply, map_comp]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun C => map g (map f C) = E)
    (t := Finset.univ.filter fun D => map g D = E) (g := map f)]
  · refine Finset.sum_congr rfl fun D hD => Finset.sum_congr ?_ fun _ _ => rfl
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD ⊢
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hD, h⟩⟩
  · intro C hC
    simpa using hC

theorem pull_id : pull K (MulActionHom.id G : S →[G] S) = AddMonoidHom.id _ := by
  refine AddMonoidHom.ext fun b => funext fun C => ?_
  rw [pull_apply, map_id, Nat.div_self (card_pos C), one_smul, AddMonoidHom.id_apply]

theorem pull_comp (f : S →[G] T) (g : T →[G] V) :
    pull K (g.comp f) = (pull K f).comp (pull K g) := by
  refine AddMonoidHom.ext fun b => funext fun C => ?_
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, pull_apply, map_comp, smul_smul]
  congr 1
  obtain ⟨a, ha⟩ := card_map_dvd f C
  obtain ⟨c, hc⟩ := card_map_dvd g (map f C)
  have e1 : card C / card (map f C) = a := by rw [ha, Nat.mul_div_cancel_left _ (card_pos _)]
  have e2 : card (map f C) / card (map g (map f C)) = c := by
    rw [hc, Nat.mul_div_cancel_left _ (card_pos _)]
  have e3 : card C / card (map g (map f C)) = c * a := by
    rw [ha, hc, mul_assoc, Nat.mul_div_cancel_left _ (card_pos _)]
  rw [e1, e2, e3, mul_comm]

/-- **The Mackey axiom (9.2) for functions on orbits** (tom Dieck, Exercise II (9.16.3)): for a
square `F : U → S`, `H : U → T`, `h : S → V`, `f : T → V` of finite `G`-sets which is a pullback
of sets, `F_* H^* = h^* f_*`. -/
theorem push_pull_of_isPullback {F : U →[G] S} {H : U →[G] T} {h : S →[G] V} {f : T →[G] V}
    (hw : ∀ u, h (F u) = f (H u)) (huniq : ∀ u u', F u = F u' → H u = H u' → u = u')
    (hex : ∀ s t, h s = f t → ∃ u, F u = s ∧ H u = t) :
    (push K F).comp (pull K H) = (pull K h).comp (push K f) := by
  classical
  refine AddMonoidHom.ext fun a => funext fun C' => ?_
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, push_apply, pull_apply]
  -- the count behind the axiom
  have count : ∀ C : orbitRel.Quotient G T,
      (∑ Q ∈ Finset.univ.filter (fun Q => map F Q = C' ∧ map H Q = C), card Q / card C) =
        if map f C = map h C' then card C' / card (map h C') else 0 := by
    intro C
    set t := C.out with ht_def
    have ht : mk t = C := mk_out C
    have hterm : ∀ Q ∈ Finset.univ.filter (fun Q => map F Q = C' ∧ map H Q = C),
        card Q / card C = (Finset.univ.filter fun u : U => mk u = Q ∧ H u = t).card := by
      intro Q hQ
      have hQ' := (Finset.mem_filter.1 hQ).2
      rw [← hQ'.2, card_div_card_map H Q (by rw [ht, hQ'.2])]
      rfl
    rw [Finset.sum_congr rfl hterm]
    have hmaps : Set.MapsTo (mk (G := G) (S := U))
        ↑(Finset.univ.filter fun u : U => mk (F u) = C' ∧ H u = t)
        ↑(Finset.univ.filter fun Q => map F Q = C' ∧ map H Q = C) := by
      intro u hu
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu ⊢
      exact ⟨hu.1, by rw [map_mk, hu.2, ht]⟩
    rw [← Finset.sum_congr rfl fun Q hQ => (show
      (Finset.filter (fun u => mk u = Q)
          (Finset.univ.filter fun u : U => mk (F u) = C' ∧ H u = t)).card =
        (Finset.univ.filter fun u : U => mk u = Q ∧ H u = t).card from by
          rw [Finset.filter_filter]
          congr 1
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨?_, h.2⟩, h.1⟩⟩
          rw [← map_mk, h.1]
          exact (Finset.mem_filter.1 hQ).2.1),
      ← Finset.card_eq_sum_card_fiberwise hmaps]
    -- the pullback identifies these points with the points of `C'` over `f t`
    have hbij : (Finset.univ.filter fun u : U => mk (F u) = C' ∧ H u = t).card =
        fiberCard h C' (f t) := by
      unfold fiberCard
      refine Finset.card_nbij F ?_ ?_ ?_
      · intro u hu
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu ⊢
        exact ⟨hu.1, by rw [hw, hu.2]⟩
      · intro u hu u' hu' huu
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hu'
        exact huniq u u' huu (hu.2.trans hu'.2.symm)
      · intro s hs
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hs
        obtain ⟨u, hFu, hHu⟩ := hex s t hs.2
        refine ⟨u, ?_, hFu⟩
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        exact ⟨by rw [hFu]; exact hs.1, hHu⟩
    rw [hbij]
    have hft : mk (f t) = map f C := by rw [← ht]; rfl
    split_ifs with hC
    · rw [card_div_card_map h C' (by rw [hft, hC])]
    · unfold fiberCard
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro s - ⟨hs, hst⟩
      exact hC (by rw [← hft, ← hst, ← hs]; rfl)
  -- regroup the left side by `C = H Q`
  rw [← Finset.sum_fiberwise (Finset.univ.filter fun Q => map F Q = C') (map H)]
  have hL : ∀ C : orbitRel.Quotient G T,
      (∑ Q ∈ Finset.univ.filter (fun Q => map F Q = C') with map H Q = C,
          (card Q / card (map H Q)) • a (map H Q)) =
        (∑ Q ∈ Finset.univ.filter (fun Q => map F Q = C' ∧ map H Q = C), card Q / card C) •
          a C := by
    intro C
    rw [Finset.sum_smul, Finset.filter_filter]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    rw [(Finset.mem_filter.1 hQ).2.2]
  rw [Finset.sum_congr rfl fun C _ => hL C, Finset.smul_sum]
  simp only [count, ite_smul, zero_smul]
  rw [Finset.sum_filter]

/-- **Additivity (9.3) for functions on orbits**: for injective equivariant maps `i : S → P`,
`j : T → P` with complementary images, `b ↦ (i^* b, j^* b)` is bijective. -/
theorem bijective_pull_pull {P : Type*} [MulAction G P] [Fintype P] {i : S →[G] P}
    {j : T →[G] P} (hi : Function.Injective i) (hj : Function.Injective j)
    (hc : IsCompl (Set.range i) (Set.range j)) :
    Function.Bijective fun b : orbitRel.Quotient G P → K => (pull K i b, pull K j b) := by
  have hpi : ∀ b, pull K i b = b ∘ map i := fun b => funext fun C => by
    rw [pull_apply, card_map_of_injective hi, Nat.div_self (card_pos C), one_smul]
    rfl
  have hpj : ∀ b, pull K j b = b ∘ map j := fun b => funext fun C => by
    rw [pull_apply, card_map_of_injective hj, Nat.div_self (card_pos C), one_smul]
    rfl
  have hcover : ∀ D : orbitRel.Quotient G P, (∃ C, map i C = D) ∨ ∃ C, map j C = D := by
    intro D
    induction D using Quotient.inductionOn with
    | h p =>
      rcases (Set.mem_union _ _ _).1 (hc.sup_eq_top ▸ Set.mem_univ p :
          p ∈ Set.range i ⊔ Set.range j) with ⟨s, rfl⟩ | ⟨t, rfl⟩
      · exact Or.inl ⟨mk s, rfl⟩
      · exact Or.inr ⟨mk t, rfl⟩
  have hdisj : ∀ C C', map i C ≠ map j C' := by
    intro C C' h
    induction C using Quotient.inductionOn with
    | h s =>
    induction C' using Quotient.inductionOn with
    | h t =>
      obtain ⟨g, hg⟩ := mk_eq_mk_iff.1 h
      refine Set.disjoint_left.1 hc.disjoint ⟨g⁻¹ • s, ?_⟩ ⟨t, rfl⟩
      rw [map_smul, ← hg, inv_smul_smul]
  simp only [hpi, hpj]
  refine ⟨fun b b' hbb => funext fun D => ?_, fun ⟨b₁, b₂⟩ => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj hbb
    rcases hcover D with ⟨C, rfl⟩ | ⟨C, rfl⟩
    · exact congr_fun h1 C
    · exact congr_fun h2 C
  · refine ⟨Function.extend (map i) b₁ (Function.extend (map j) b₂ 0), ?_⟩
    refine Prod.ext (funext fun C => (map_injective hi).extend_apply _ _ C) (funext fun C => ?_)
    change Function.extend (map i) b₁ _ (map j C) = b₂ C
    rw [Function.extend_apply' _ _ _ fun ⟨C', hC'⟩ => hdisj C' C hC',
      (map_injective hj).extend_apply]

end Functions

end OrbitFunction

namespace MackeyFunctor

variable (G : Type u) [Group G]

attribute [local instance] FintypeCat.fintype

/-- A morphism of finite `G`-sets as an equivariant map. -/
def toMulActionHom {S T : Action FintypeCat.{w} G} (f : S ⟶ T) : S.V →[G] T.V where
  toFun := f.hom
  map_smul' g x := ConcreteCategory.congr_hom (f.comm g) x

/-- **Example (9.8)** (tom Dieck, *Transformation Groups*, II (9.8), p. 165). For an abelian
group `K`, the Mackey functor `M(S) = Abb(S/G, K)` of functions on the orbits, with
`f_* a (D) = Σ {a(C) | f C = D}` and `f^* b (C) = (|C| / |f C|) b(f C)`. The Mackey axiom (9.2)
is Exercise (9.16.3). -/
def orbitFunctions (K : Type v) [AddCommGroup K] : MackeyFunctor.{u, max w v, w} G where
  obj S := orbitRel.Quotient G S.V → K
  push f := OrbitFunction.push K (toMulActionHom G f)
  pull f := OrbitFunction.pull K (toMulActionHom G f)
  push_id S := OrbitFunction.push_id
  push_comp f g := OrbitFunction.push_comp (toMulActionHom G f) (toMulActionHom G g)
  pull_id S := OrbitFunction.pull_id
  pull_comp f g := OrbitFunction.pull_comp (toMulActionHom G f) (toMulActionHom G g)
  mackey {U S T V F H h f} hpb := by
    obtain ⟨hw, huniq, hex⟩ :=
      (Types.isPullback_iff _ _ _ _).1 (hpb.map (forget (Action FintypeCat.{w} G)))
    exact OrbitFunction.push_pull_of_isPullback (F := toMulActionHom G F)
      (H := toMulActionHom G H) (h := toMulActionHom G h) (f := toMulActionHom G f)
      (fun u => ConcreteCategory.congr_hom hw u) (fun u u' h1 h2 => huniq u u' ⟨h1, h2⟩)
      (fun s t hst => hex s t hst)
  additive {S T} c hc := by
    have : PreservesColimitsOfShape (Discrete WalkingPair) (forget (Action FintypeCat.{w} G)) := by
      change PreservesColimitsOfShape _ (Action.forget FintypeCat G ⋙ FintypeCat.incl)
      infer_instance
    have hc' := isColimitMapCoconeBinaryCofanEquiv (forget (Action FintypeCat.{w} G)) c.inl c.inr
      (isColimitOfPreserves (forget (Action FintypeCat.{w} G))
        (hc.ofIsoColimit (BinaryCofan.ext (Iso.refl _) (by simp) (by simp))))
    obtain ⟨hi, hj, hcompl⟩ := (Types.binaryCofan_isColimit_iff _).1 ⟨hc'⟩
    exact OrbitFunction.bijective_pull_pull (i := toMulActionHom G c.inl)
      (j := toMulActionHom G c.inr) hi hj hcompl

end MackeyFunctor

end TopComb
