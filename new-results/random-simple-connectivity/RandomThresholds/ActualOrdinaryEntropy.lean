import RandomThresholds.OrdinarySubcriticalValue
import RandomThresholds.PlanarEnumerationTriangleCap
import RandomThresholds.PlanarEnumerationFamilyRelabel
import RandomThresholds.IrredAmbientStability

open Finset Set Function PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open scoped Classical
noncomputable section

namespace RandomThresholds.ActualOrdinaryEntropy
open PlanarEnumeration IrredAmbientStability OrdinarySubcriticalValue
variable {V W : Type} [LinearOrder V] [LinearOrder W] [Finite V] [Finite W]

def sphereOrder (A : OrderedSphere V) (i : Fin 3) :
    V := A.order.get (Fin.cast A.order_length.symm i)

omit [Finite V] in theorem sphereOrder_injective (A : OrderedSphere V) : Injective (sphereOrder A) := by
  have hn : A.order.Nodup := List.nodup_iff_length_dedup_eq.mpr
    (by rw [← List.card_toFinset,A.order_set,A.rooted.root_card,A.order_length])
  intro i j h
  exact Fin.cast_injective _ ((List.Nodup.get_inj_iff hn).mp h)

omit [Finite V] in theorem sphereOrder_root (A : OrderedSphere V) :
    ({sphereOrder A 0,sphereOrder A 1,sphereOrder A 2}:Finset V)=A.rooted.root := by
  rw [← A.order_set]
  ext x
  constructor
  · intro hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> exact List.mem_toFinset.mpr (List.get_mem _ _)
  · intro hx
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hx)
    let j : Fin 3 := Fin.cast A.order_length i
    have hj : sphereOrder A j=x := hi
    have hjc : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases hjc with h|h|h <;> simp [h,← hj]

omit [Finite V] [Finite W] in
theorem puncture_mapped_exists (A : OrderedSphere V) (e : V ↪ W) :
    ∃ K : OrderedDisk W 0,
      (∀ i : Fin 3,K.order i=e (sphereOrder A i)) ∧ capTriangle K=A.rooted.sphere.map e ∧
      K.disk.vertices=Set.range e := by
  have hS : (A.rooted.sphere.map e).IsCombinatorialSphere 2 := A.rooted.isSphere.map e e.injective
  have hroot : ({e (sphereOrder A 0),e (sphereOrder A 1),e (sphereOrder A 2)}:Finset W)∈A.rooted.sphere.map e :=
    mem_map_iff.mpr ⟨({sphereOrder A 0,sphereOrder A 1,sphereOrder A 2}:Finset V), by rw [sphereOrder_root]; exact A.rooted.root_mem,by simp⟩
  obtain ⟨K,_,h0,h1,h2,hcap,hv⟩ := rootedSphere_ordered_puncture hS
    (fun h => by have := sphereOrder_injective A (e.injective h); omega)
    (fun h => by have := sphereOrder_injective A (e.injective h); omega)
    (fun h => by have := sphereOrder_injective A (e.injective h); omega) hroot
  refine ⟨K,?_,hcap,?_⟩
  · intro i
    fin_cases i <;> assumption
  · rw [hv,mapped_vertices,A.full_vertices,Set.image_univ]

def puncturedSphere (C : RootedSphereClass V) (e : V ↪ W) : OrderedDisk W 0 :=
  Classical.choose (puncture_mapped_exists C.out e)

omit [Finite V] [Finite W] in theorem puncturedSphere_spec (C : RootedSphereClass V) (e : V ↪ W) :
    (∀ i : Fin 3,(puncturedSphere C e).order i=e (sphereOrder C.out i)) ∧
      capTriangle (puncturedSphere C e)=C.out.rooted.sphere.map e ∧
      (puncturedSphere C e).disk.vertices=Set.range e :=
  Classical.choose_spec (puncture_mapped_exists C.out e)

def sphereToDiskClass (e : V ↪ W) (C : RootedSphereClass V) :
    RootedDiskSizeClass W 0 (Nat.card V-3) := by
  refine ⟨diskShape (puncturedSphere C e),?_⟩
  change (puncturedSphere C e).interiorCount=_
  unfold OrderedDisk.interiorCount
  rw [(puncturedSphere_spec C e).2.2,Set.ncard_range_of_injective e.injective]

omit [Finite W] in theorem sphereToDiskClass_injective (e : V ↪ W) (hV : Nonempty V) :
    Injective (sphereToDiskClass e) := by
  let : Nonempty V := hV
  intro C D h
  have he := congrArg Subtype.val h
  obtain ⟨p,hp,hpo⟩ := Quotient.exact he
  change (puncturedSphere C e).disk.map p=(puncturedSphere D e).disk at hp
  have hCD : (puncturedSphere C e).relabel p=puncturedSphere D e :=
    OrderedDisk.rel_extensional p hp hpo
  have hMap : (C.out.rooted.sphere.map e).map p=D.out.rooted.sphere.map e := by
    rw [← (puncturedSphere_spec C e).2.1,← capTriangle_relabel,hCD,(puncturedSphere_spec D e).2.1]
  have hRange : ∀ u,p (e u)∈Set.range e := by
    intro u
    have hu : p (e u)∈((C.out.rooted.sphere.map e).map p).vertices := by
      rw [mapped_vertices,mapped_vertices,C.out.full_vertices]
      exact ⟨e u,⟨u,trivial,rfl⟩,rfl⟩
    rw [hMap,mapped_vertices,D.out.full_vertices] at hu
    simpa only [Set.image_univ] using hu
  let f : V→V := fun u => Function.invFun e (p (e u))
  have hef (u : V) : e (f u)=p (e u) := by
    obtain ⟨v,hv⟩ := hRange u
    change e (Function.invFun e (p (e u)))=_
    rw [← hv,Function.leftInverse_invFun e.injective v]
  have hf : Injective f := by
    intro u v h
    exact e.injective (p.injective ((hef u).symm.trans ((congrArg e h).trans (hef v))))
  let g : Equiv.Perm V := Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩
  have hMap' : (C.out.rooted.sphere.map g).map e=D.out.rooted.sphere.map e := by
    rw [PreAbstractSimplicialComplex.map_map,← hMap,PreAbstractSimplicialComplex.map_map]
    congr 1
    funext u
    exact hef u
  have hMap'' := congrArg (fun L : PC W => L.comap e) hMap'
  rw [comap_map_of_injective e.injective,comap_map_of_injective e.injective] at hMap''
  have hOrd (i : Fin 3) : g (sphereOrder C.out i)=sphereOrder D.out i := by
    apply e.injective
    change e (f (sphereOrder C.out i))=_
    rw [hef,← (puncturedSphere_spec C e).1 i,hpo i,(puncturedSphere_spec D e).1 i]
  have hOrder : C.out.order.map g=D.out.order := by
    apply List.ext_get (by simp [C.out.order_length,D.out.order_length])
    intro i hi hi'
    have hi3 : i<3 := by simpa [D.out.order_length] using hi'
    change (C.out.order.map g)[i]=D.out.order[i]
    rw [List.getElem_map]
    exact hOrd ⟨i,hi3⟩
  rw [← Quotient.out_eq C,← Quotient.out_eq D]
  exact Quotient.sound ⟨g,hMap'',hOrder⟩

theorem rooted_sphere_count_bound (hV : 3≤Nat.card V) :
    (Nat.card (RootedSphereClass V):ℝ)≤(32/27)*(256/27)^(Nat.card V-3) := by
  let : Fintype V := Fintype.ofFinite V
  let W := Fin (Nat.card V+2)
  have hcard : Fintype.card V≤Fintype.card W := by rw [← Nat.card_eq_fintype_card]; simp [W]
  let e : V ↪ W := Classical.choice (Function.Embedding.nonempty_of_card_le hcard)
  have hne : Nonempty V := by
    by_contra h
    have he : IsEmpty V := not_nonempty_iff.mp h
    rw [Nat.card_of_isEmpty] at hV
    omega
  have hi := sphereToDiskClass_injective e hne
  have hfin : Finite (RootedSphereClass V) := Finite.of_injective _ hi
  have hc : Nat.card (RootedSphereClass V)≤Nat.card (RootedDiskSizeClass W 0 (Nat.card V-3)) :=
    Nat.card_le_card_of_injective _ hi
  have hW : (Nat.card V-3)+5≤Nat.card W := by rw [show Nat.card W=Nat.card V+2 by simp [W]]; omega
  have hb := actual_ordinary_count_bound (W:=W) (Nat.card V-3) hW
  have hc' : (Nat.card (RootedSphereClass V):ℝ)≤(rootedDiskCount W 0 (Nat.card V-3):ℝ) := by exact_mod_cast hc
  exact hc'.trans hb

omit [LinearOrder V] in
/-- Ordinary marked spheres (without leaf restrictions) may be encoded
by an ordinary rooted sphere and at most J distinct triangular marks.
The alphabet of potential marks has exactly choose(|V|,3) elements. -/
theorem ordinary_mark_choices (J : ℕ) :
    (Nat.card {F : Finset {f : Finset V // f.card=3} // F.card≤J}:ℝ) ≤
      ((Nat.card V).choose 3+1:ℕ)^J := by
  -- Each marked set has an increasing list of length at most J;
  -- pad with none to obtain a fixed-length list over the augmented alphabet.
  classical
  let T := {f : Finset V // f.card=3}
  let : Fintype V := Fintype.ofFinite V
  let code (F : {F : Finset T // F.card≤J}) : Fin J → Option T := fun i =>
    if h : i.val<F.val.card then some (F.val.toList.get ⟨i.val,by simpa using h⟩) else none
  have hi : Injective code := by
    intro a b hab
    apply Subtype.ext
    ext x
    have helper (F : {F : Finset T // F.card≤J}) : x∈F.val ↔ ∃ i : Fin J,code F i=some x := by
      constructor
      · intro hx
        obtain ⟨i,hi⟩ := List.mem_iff_get.mp (by simpa using hx : x∈F.val.toList)
        have hin : i.val<F.val.card := by simpa using i.isLt
        refine ⟨⟨i.val,by omega⟩,?_⟩
        dsimp only [code]
        rw [dite_eq_left hin]
        exact congrArg some hi
      · rintro ⟨i,hi⟩
        dsimp only [code] at hi
        split_ifs at hi with h
        · have hx := List.get_mem F.val.toList ⟨i.val,by simpa using h⟩
          rw [Option.some.inj hi] at hx
          simpa using hx
    rw [helper a,helper b,hab]
  have hc := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_eq_fintype_card (α:=Fin J→Option T),Fintype.card_fun,Fintype.card_fin,Fintype.card_option,← Nat.card_eq_fintype_card (α:=T)] at hc
  have hn := Fintype.card_finset_len (α:=V) 3
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card (α:=V)] at hn
  rw [show Nat.card T = (Nat.card V).choose 3 from hn] at hc
  exact_mod_cast hc


abbrev OrdinaryMarkedSphereClass (V : Type) [LinearOrder V] (J : ℕ) :=
  {p : RootedSphereClass V × Finset {f : Finset V // f.card=3} //
    p.2.card≤J ∧ ∀ f∈p.2,f.val∈p.1.out.rooted.sphere}

/-- Genuine rooted sphere classes with at most J marked original
triangles have the ordinary planar entropy base 256/27 and a polynomial
mark factor. This bound makes no irreducibility or leaf condition. -/
theorem ordinary_marked_sphere_count_bound (hV : 3≤Nat.card V) (J : ℕ) :
    (Nat.card (OrdinaryMarkedSphereClass V J):ℝ)≤
      (32/27)*(256/27)^(Nat.card V-3)*(((Nat.card V).choose 3+1:ℕ):ℝ)^J := by
  let : Fintype V := Fintype.ofFinite V
  let W := Fin (Nat.card V+2)
  have hcard : Fintype.card V≤Fintype.card W := by rw [← Nat.card_eq_fintype_card]; simp [W]
  let e : V ↪ W := Classical.choice (Function.Embedding.nonempty_of_card_le hcard)
  have hne : Nonempty V := by
    by_contra h
    have he : IsEmpty V := not_nonempty_iff.mp h
    rw [Nat.card_of_isEmpty] at hV
    omega
  have hfin : Finite (RootedSphereClass V) := Finite.of_injective _ (sphereToDiskClass_injective e hne)
  let f : OrdinaryMarkedSphereClass V J → RootedSphereClass V × {F : Finset {f : Finset V // f.card=3} // F.card≤J} :=
    fun p => (p.val.1,⟨p.val.2,p.property.1⟩)
  have hi : Injective f := by
    intro a b h
    apply Subtype.ext
    exact Prod.ext (congrArg (fun p : RootedSphereClass V × {F : Finset {r : Finset V // r.card=3} // F.card≤J} => p.1) h) (congrArg (fun p : RootedSphereClass V × {F : Finset {r : Finset V // r.card=3} // F.card≤J} => p.2.val) h)
  have hc := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_prod] at hc
  have hc' : (Nat.card (OrdinaryMarkedSphereClass V J):ℝ) ≤
      (Nat.card (RootedSphereClass V):ℝ)*(Nat.card {F : Finset {f : Finset V // f.card=3} // F.card≤J}:ℝ) := by exact_mod_cast hc
  exact hc'.trans (mul_le_mul (rooted_sphere_count_bound hV) (ordinary_mark_choices (V:=V) J)
    (by positivity) (by positivity))

end RandomThresholds.ActualOrdinaryEntropy
