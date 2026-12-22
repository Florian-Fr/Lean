module

import TopComb.TransformationGroups.AbelianBundleComparison

/-! Abelian bundle classes and the Borel homomorphism, tom Dieck I (8.20). -/

#check @TopComb.AbelianBundle.descriptions
/--
info: 'TopComb.AbelianBundle.descriptions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.descriptions

#check @TopComb.AbelianBundle.gauge
/--
info: 'TopComb.AbelianBundle.gauge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.gauge

#check @TopComb.AbelianBundle.Classes
/--
info: 'TopComb.AbelianBundle.Classes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.Classes

#check @TopComb.AbelianBundle.classOf_eq_iff
/--
info: 'TopComb.AbelianBundle.classOf_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.classOf_eq_iff

#check @TopComb.AbelianBundle.exists_presentation
/--
info: 'TopComb.AbelianBundle.exists_presentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.exists_presentation

#check @TopComb.AbelianBundle.Data.Total.principal
/--
info: 'TopComb.AbelianBundle.Data.Total.principal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.Data.Total.principal

#check @TopComb.AbelianBundle.Data.Total.bundle
/--
info: 'TopComb.AbelianBundle.Data.Total.bundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.Data.Total.bundle

#check @TopComb.AbelianBundle.Data.Total.presents
/--
info: 'TopComb.AbelianBundle.Data.Total.presents' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.Data.Total.presents

#check @TopComb.AbelianBundle.Presents.eq_iff_iso
/--
info: 'TopComb.AbelianBundle.Presents.eq_iff_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.Presents.eq_iff_iso

#check @TopComb.AbelianBundle.bundleClass
/--
info: 'TopComb.AbelianBundle.bundleClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.bundleClass

#check @TopComb.AbelianBundle.bundleClass_eq_iff_iso
/--
info: 'TopComb.AbelianBundle.bundleClass_eq_iff_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.bundleClass_eq_iff_iso

#check @TopComb.AbelianBundle.exists_bundleClass
/--
info: 'TopComb.AbelianBundle.exists_bundleClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.exists_bundleClass

#check @TopComb.AbelianBundle.changeOfBase
/--
info: 'TopComb.AbelianBundle.changeOfBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.changeOfBase

#check @TopComb.AbelianBundle.changeOfBase_gauge
/--
info: 'TopComb.AbelianBundle.changeOfBase_gauge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.changeOfBase_gauge

#check @TopComb.AbelianBundle.alpha
/--
info: 'TopComb.AbelianBundle.alpha' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.alpha

#check @TopComb.AbelianBundle.alpha_classOf
/--
info: 'TopComb.AbelianBundle.alpha_classOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.alpha_classOf

#check @TopComb.AbelianBundle.Presents.borel_homeomorph
/--
info: 'TopComb.AbelianBundle.Presents.borel_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.Presents.borel_homeomorph

#check @TopComb.AbelianBundle.borelBundle
/--
info: 'TopComb.AbelianBundle.borelBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.borelBundle

#check @TopComb.AbelianBundle.alpha_bundleClass
/--
info: 'TopComb.AbelianBundle.alpha_bundleClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.alpha_bundleClass

#check @TopComb.AbelianBundle.pull
/--
info: 'TopComb.AbelianBundle.pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.pull

#check @TopComb.AbelianBundle.bundleClass_eq_pull
/--
info: 'TopComb.AbelianBundle.bundleClass_eq_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.bundleClass_eq_pull

#check @TopComb.AbelianBundle.bundleClass_pullback
/--
info: 'TopComb.AbelianBundle.bundleClass_pullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.bundleClass_pullback

#check @TopComb.AbelianBundle.alpha_natural
/--
info: 'TopComb.AbelianBundle.alpha_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.alpha_natural

#check @TopComb.AbelianBundle.universal
/--
info: 'TopComb.AbelianBundle.universal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.universal

#check @TopComb.AbelianBundle.exists_classifying_map
/--
info: 'TopComb.AbelianBundle.exists_classifying_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.exists_classifying_map

#check @TopComb.AbelianBundle.pull_universal_eq_iff
/--
info: 'TopComb.AbelianBundle.pull_universal_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.pull_universal_eq_iff

#check @TopComb.AbelianBundle.classify
/--
info: 'TopComb.AbelianBundle.classify' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.classify

#check @TopComb.AbelianBundle.alpha_classify
/--
info: 'TopComb.AbelianBundle.alpha_classify' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.alpha_classify

#check @TopComb.AbelianBundle.numerable_of_metrizable
/--
info: 'TopComb.AbelianBundle.numerable_of_metrizable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.numerable_of_metrizable

#check @TopComb.AbelianBundle.all_classified
/--
info: 'TopComb.AbelianBundle.all_classified' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.all_classified

#check @TopComb.AbelianBundle.exists_multiplication
/--
info: 'TopComb.AbelianBundle.exists_multiplication' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.exists_multiplication

#check @TopComb.AbelianBundle.exists_inversion
/--
info: 'TopComb.AbelianBundle.exists_inversion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.exists_inversion

#check @TopComb.AbelianBundle.numerableClasses
/--
info: 'TopComb.AbelianBundle.numerableClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.numerableClasses

#check @TopComb.AbelianBundle.mem_numerableClasses
/--
info: 'TopComb.AbelianBundle.mem_numerableClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.mem_numerableClasses

#check @TopComb.AbelianBundle.classEquiv
/--
info: 'TopComb.AbelianBundle.classEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.classEquiv

#check @TopComb.AbelianBundle.classGroup
/--
info: 'TopComb.AbelianBundle.classGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.classGroup

#check @TopComb.AbelianBundle.alphaClasses
/--
info: 'TopComb.AbelianBundle.alphaClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.alphaClasses

#check @TopComb.AbelianBundle.alphaClasses_mk
/--
info: 'TopComb.AbelianBundle.alphaClasses_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.alphaClasses_mk

#check @TopComb.AbelianBundle.ordinaryUniversal
/--
info: 'TopComb.AbelianBundle.ordinaryUniversal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.ordinaryUniversal

#check @TopComb.AbelianBundle.pull_ordinary_eq_iff
/--
info: 'TopComb.AbelianBundle.pull_ordinary_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.pull_ordinary_eq_iff

#check @TopComb.AbelianBundle.mem_ordinary_iff
/--
info: 'TopComb.AbelianBundle.mem_ordinary_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.mem_ordinary_iff

#check @TopComb.AbelianBundle.ordinaryEquiv
/--
info: 'TopComb.AbelianBundle.ordinaryEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.ordinaryEquiv

#check @TopComb.AbelianBundle.ordinaryGroup
/--
info: 'TopComb.AbelianBundle.ordinaryGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.ordinaryGroup

#check @TopComb.AbelianBundle.exists_borel_classifier
/--
info: 'TopComb.AbelianBundle.exists_borel_classifier' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.exists_borel_classifier

#check @TopComb.AbelianBundle.alpha_classifier_formula
/--
info: 'TopComb.AbelianBundle.alpha_classifier_formula' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.alpha_classifier_formula

#check @TopComb.AbelianBundle.alpha_mem
/--
info: 'TopComb.AbelianBundle.alpha_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.alpha_mem

#check @TopComb.AbelianBundle.alphaNumerable
/--
info: 'TopComb.AbelianBundle.alphaNumerable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.alphaNumerable

#check @TopComb.AbelianBundle.alphaNumerable_val
/--
info: 'TopComb.AbelianBundle.alphaNumerable_val' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.alphaNumerable_val

#check @TopComb.AbelianBundle.alphaHomotopy
/--
info: 'TopComb.AbelianBundle.alphaHomotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.alphaHomotopy

#check @TopComb.AbelianBundle.alphaHomotopy_commutes
/--
info: 'TopComb.AbelianBundle.alphaHomotopy_commutes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.alphaHomotopy_commutes

#check @TopComb.AbelianBundle.alphaHomotopy_mk
/--
info: 'TopComb.AbelianBundle.alphaHomotopy_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.alphaHomotopy_mk

#check @TopComb.AbelianBundle.comparison_pull
/--
info: 'TopComb.AbelianBundle.comparison_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.comparison_pull

#check @TopComb.AbelianBundle.alpha_comparison
/--
info: 'TopComb.AbelianBundle.alpha_comparison' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.alpha_comparison
