module

public import TopComb.TransformationGroups.UniversalTwistedQuotient
public import PaperLib.Topology.BorsukUlam.EquivariantHomotopy

/-!
# Orbit and Borel functors on homotopy classes

T. tom Dieck, *Transformation Groups*, I §8, pp. 62–63. We write `Q X` for
the orbit space and `P X` for the Borel construction. Naturality of the map
`P X → Q X` will let us compare the two contravariant homotopy-set functors.
-/

@[expose] public section

noncomputable section

open MulAction TauCeti

namespace TopComb.BorelComparison

section Ordinary

variable {W X Y Z : Type*} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-- Homotopy as a setoid on continuous maps. -/
def homotopySetoid (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] : Setoid C(X,Y) where
  r := ContinuousMap.Homotopic
  iseqv := ⟨ContinuousMap.Homotopic.refl, fun h => h.symm, fun h k => h.trans k⟩

/-- The set `[X,Y]` of ordinary homotopy classes. -/
def Classes (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :=
  Quotient (homotopySetoid X Y)

namespace Classes

/-- Passage to the homotopy class. -/
def mk (f : C(X,Y)) : Classes X Y := Quotient.mk _ f

theorem mk_eq_iff {f g : C(X,Y)} : mk f = mk g ↔ f.Homotopic g := Quotient.eq

@[elab_as_elim]
theorem ind {motive : Classes X Y → Prop} (h : ∀ f, motive (mk f)) (x : Classes X Y) : motive x :=
  Quotient.ind h x

/-- Composition of ordinary homotopy classes. -/
def comp : Classes Y Z → Classes X Y → Classes X Z :=
  Quotient.map₂ ContinuousMap.comp fun _ _ hg _ _ hf => ContinuousMap.Homotopic.comp hg hf

@[simp] theorem comp_mk (g : C(Y,Z)) (f : C(X,Y)) : (mk g).comp (mk f) = mk (g.comp f) := rfl

@[simp] theorem comp_id (f : Classes X Y) : f.comp (mk (ContinuousMap.id X)) = f := by
  induction f using ind
  rfl

@[simp] theorem id_comp (f : Classes X Y) : (mk (ContinuousMap.id Y)).comp f = f := by
  induction f using ind
  rfl

theorem comp_assoc (h : Classes Y Z) (g : Classes X Y) (f : Classes W X) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  induction h using ind
  induction g using ind
  induction f using ind
  rfl

/-- Precomposition by a homotopy equivalence is a bijection on homotopy classes. -/
theorem bijective_precomp (e : ContinuousMap.HomotopyEquiv X Y) :
    Function.Bijective (fun f : Classes Y Z => f.comp (mk e.toFun)) := by
  have left (f : Classes Y Z) : (f.comp (mk e.toFun)).comp (mk e.invFun) = f := by
    rw [comp_assoc, comp_mk, mk_eq_iff.mpr e.right_inv, comp_id]
  have right (f : Classes X Z) : (f.comp (mk e.invFun)).comp (mk e.toFun) = f := by
    rw [comp_assoc, comp_mk, mk_eq_iff.mpr e.left_inv, comp_id]
  exact ⟨Function.LeftInverse.injective (g := fun f : Classes X Z => f.comp (mk e.invFun)) left,
    fun f => ⟨_, right f⟩⟩

end Classes

end Ordinary

open MilnorJoin

variable {G X Y Z : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z] [MulAction G X] [MulAction G Y] [MulAction G Z]

/-- The orbit space functor. -/
abbrev Q (G X : Type*) [Group G] [MulAction G X] := orbitRel.Quotient G X

/-- The Borel functor. -/
abbrev P (G X : Type*) [Group G] [MulAction G X] := BalancedProduct G (MilnorJoin G) X

/-- The map on orbit spaces induced by a `G`-map. -/
def orbitMap (f : EquivariantMap G X Y) : C(Q G X, Q G Y) :=
  onOrbits f.toContinuousMap f.map_smul

/-- Apply the Borel construction to a `G`-map. -/
def map (f : EquivariantMap G X Y) : C(P G X, P G Y) :=
  borelMap f.toContinuousMap f.map_smul

/-- The comparison `r : P X → Q X`. -/
def r (G X : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X] :
    C(P G X, Q G X) := onOrbits ContinuousMap.snd (fun (_ : G) _ => rfl)

/-- The projection `p_X : P X → BG`. -/
def p (G X : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X] :
    C(P G X, Base G) := onOrbits ContinuousMap.fst (fun (_ : G) _ => rfl)

theorem map_mk (f : EquivariantMap G X Y) (e : MilnorJoin G) (x : X) :
    map f (BalancedProduct.mk G e x) = BalancedProduct.mk G e (f x) := rfl

theorem map_comp (g : EquivariantMap G Y Z) (f : EquivariantMap G X Y) :
    map (g.comp f) = (map g).comp (map f) := by ext ⟨x⟩; rfl

omit [TopologicalSpace G] in
theorem orbitMap_comp (g : EquivariantMap G Y Z) (f : EquivariantMap G X Y) :
    orbitMap (g.comp f) = (orbitMap g).comp (orbitMap f) := by ext ⟨x⟩; rfl

theorem map_id : map (EquivariantMap.id G X) = ContinuousMap.id (P G X) := by
  ext ⟨x⟩
  rfl

omit [TopologicalSpace G] in
theorem orbitMap_id : orbitMap (EquivariantMap.id G X) = ContinuousMap.id (Q G X) := by
  ext ⟨x⟩
  rfl

theorem r_natural (f : EquivariantMap G X Y) :
    (r G Y).comp (map f) = (orbitMap f).comp (r G X) := by ext ⟨x⟩; rfl

omit [TopologicalSpace G] in
theorem orbitMap_homotopic [ContinuousConstSMul G X] {f g : EquivariantMap G X Y}
    (h : EquivariantHomotopic f g) : (orbitMap f).Homotopic (orbitMap g) := by
  obtain ⟨H⟩ := h
  exact homotopy_onOrbits (F₀ := f.toContinuousMap) (F₁ := g.toContinuousMap)
    (fun _ => rfl) (fun _ => rfl) ⟨⟨H.toHomotopy, H.prop'⟩⟩

variable [IsTopologicalGroup G] [ContinuousConstSMul G X]

theorem map_homotopic {f g : EquivariantMap G X Y} (h : EquivariantHomotopic f g) :
    (map f).Homotopic (map g) := by
  obtain ⟨H⟩ := h
  let F := (ContinuousMap.Homotopy.refl (ContinuousMap.id (MilnorJoin G))).prodMap H.toHomotopy
  have he (t : unitInterval) (a : G) (z : MilnorJoin G × X) :
      F (t, a • z) = a • F (t, z) := Prod.ext rfl (H.prop' t a z.2)
  exact homotopy_onOrbits (fun _ => rfl) (fun _ => rfl) ⟨⟨F, he⟩⟩

/-- Apply `P` to equivariant homotopy classes. -/
def PMap : EquivariantHomotopyClasses G X Y → Classes (P G X) (P G Y) :=
  Quotient.map map fun _ _ h => map_homotopic h

@[simp] theorem PMap_mk (f : EquivariantMap G X Y) :
    PMap (EquivariantHomotopyClasses.mk f) = Classes.mk (map f) := rfl

/-- Apply `Q` to equivariant homotopy classes. -/
def QMap : EquivariantHomotopyClasses G X Y → Classes (Q G X) (Q G Y) :=
  Quotient.map orbitMap fun _ _ h => orbitMap_homotopic h

omit [TopologicalSpace G] [IsTopologicalGroup G] in
@[simp] theorem QMap_mk (f : EquivariantMap G X Y) :
    QMap (EquivariantHomotopyClasses.mk f) = Classes.mk (orbitMap f) := rfl

/-- The comparison induces a bijection on homotopy classes out of a principal space. -/
theorem bijective_r {M : Type*} [TopologicalSpace M] (h : IsNumerablePrincipal G X) :
    Function.Bijective (fun u : Classes (Q G X) M => u.comp (Classes.mk (r G X))) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨e, he⟩ := borel_projection l hl
  have hr : r G X = e.toFun := by
    ext ⟨⟨a, x⟩⟩
    exact (he a x).symm
  rw [hr]
  exact Classes.bijective_precomp e

end TopComb.BorelComparison
