{-# OPTIONS --safe --cubical #-}
{-
  A computation-friendly Σ ⊣ Ω adjunction (overview.md §2.4, §3.2).

  The library already provides the two transposes and the round-trip laws
  (`toΩ→fromSusp`, `fromSusp→toΩ`, `ΩSuspAdjointIso` in
  Cubical.HITs.Susp.Properties); here we re-export them under the proof's
  names and add: the counit ε, the triangle identity (Lemma 4), the co-H
  sum ⊞, and the naturality/transposition laws used downstream.
-}
module Untruncated.Adjunction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Sigma
open import Cubical.HITs.Susp
open import Cubical.Homotopy.Loopspace

open import Untruncated.Retract

private
  variable
    ℓ ℓ' ℓ'' : Level
    A A' : Pointed ℓ
    B : Pointed ℓ'
    C : Pointed ℓ''

-- the unit η : X →∙ Ω Σ X is the library's toSuspPointed
η : (X : Pointed ℓ) → X →∙ Ω (Susp∙ (typ X))
η = toSuspPointed

-- inverse transpose: (A →∙ Ω B) → (Σ A →∙ B), defined directly on the HIT
fromΩ : (A →∙ Ω B) → (Susp∙ (typ A) →∙ B)
fromΩ = toΩ→fromSusp

-- transpose: (Σ A →∙ B) → (A →∙ Ω B)
hat : (Susp∙ (typ A) →∙ B) → (A →∙ Ω B)
hat = fromSusp→toΩ

-- the transpose is Ω→ f precomposed with the unit (needed to inherit
-- the Ω→ functor laws)
hat≡Ω→∘η : (f : Susp∙ (typ A) →∙ B) → hat f ≡ Ω→ f ∘∙ η A
hat≡Ω→∘η f = →∙Homogeneous≡ (isHomogeneousPath _ _) refl

-- β-law: transposing the inverse transpose is the identity
hatβ : (h : A →∙ Ω B) → hat {A = A} (fromΩ h) ≡ h
hatβ {A = A} {B = B} = Iso.leftInv (ΩSuspAdjointIso {A = A} {B = B})

-- η-law
fromΩη : (f : Susp∙ (typ A) →∙ B) → fromΩ (hat {A = A} f) ≡ f
fromΩη {A = A} {B = B} = Iso.rightInv (ΩSuspAdjointIso {A = A} {B = B})

-- transposition equality principle: to prove f ≡ g for maps out of a
-- suspension, it suffices to compare their transposes
hatInj : {f g : Susp∙ (typ A) →∙ B} → hat f ≡ hat g → f ≡ g
hatInj {A = A} {B = B} = isoInvInjective (ΩSuspAdjointIso {A = A} {B = B}) _ _

-- naturality of the transpose in the codomain
hatNat : (h : B →∙ C) (f : Susp∙ (typ A) →∙ B)
       → hat (h ∘∙ f) ≡ Ω→ h ∘∙ hat f
hatNat {A = A} h f =
    hat≡Ω→∘η (h ∘∙ f)
  ∙ cong (_∘∙ η A) (Ω→∘∙ h f)
  ∙ ∘∙-assoc (Ω→ h) (Ω→ f) (η A)
  ∙ cong (Ω→ h ∘∙_) (sym (hat≡Ω→∘η f))

-- naturality of the unit: toSusp commutes with suspFun
toSuspNat : (u : A →∙ B) (a : typ A)
          → cong (suspFun (fst u)) (toSusp A a) ≡ toSusp B (fst u a)
toSuspNat {A = A} {B = B} u a =
    cong-∙ (suspFun (fst u)) (merid a) (sym (merid (pt A)))
  ∙ (λ i → merid (fst u a) ∙ sym (merid (snd u i)))

-- naturality of the transpose in the domain
hatNatDom : (u : A →∙ B) (F : Susp∙ (typ B) →∙ C)
          → hat {A = A} (F ∘∙ suspFun∙ (fst u)) ≡ hat {A = B} F ∘∙ u
hatNatDom {A = A} {B = B} u F =
  →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ a →
    λ k → sym (lUnit (snd F) (~ k))
        ∙∙ cong (fst F) (toSuspNat u a k)
        ∙∙ lUnit (snd F) (~ k))

-- the transpose of the identity is the unit
hatId : (A : Pointed ℓ) → hat {A = A} (id∙ (Susp∙ (typ A))) ≡ η A
hatId A = hat≡Ω→∘η (id∙ (Susp∙ (typ A)))
        ∙ cong (_∘∙ η A) Ω→id
        ∙ ∘∙-idʳ (η A)

-- the transpose of a suspended map is the unit composed with the map
hatSuspFun : (u : A →∙ B)
           → hat {A = A} (suspFun∙ (fst u)) ≡ η B ∘∙ u
hatSuspFun {A = A} {B = B} u =
    cong (hat {A = A}) (sym (∘∙-idʳ (suspFun∙ (fst u))))
  ∙ hatNatDom u (id∙ (Susp∙ (typ B)))
  ∙ cong (_∘∙ u) (hatId B)

-- the counit ε : Σ Ω Z →∙ Z
ε : (Z : Pointed ℓ) → Susp∙ (typ (Ω Z)) →∙ Z
ε Z = fromΩ (id∙ (Ω Z))

-- triangle identity (Lemma 4): ε ∘ Σ η ∼ id
triangle : (X : Pointed ℓ)
         → ε (Susp∙ (typ X)) ∘∙ suspFun∙ (toSusp X) ≡ id∙ (Susp∙ (typ X))
triangle X = ΣPathP (funExt T , sym (rUnit refl))
  where
  T : (x : Susp (typ X))
    → fst (ε (Susp∙ (typ X))) (suspFun (toSusp X) x) ≡ x
  T north = refl
  T south = merid (pt X)
  T (merid x i) j =
    compPath-filler (merid x) (sym (merid (pt X))) (~ j) i

-- Lemma 4 as a retract
triangle⊴ : (X : Pointed ℓ)
          → Susp∙ (typ X) ⊴ Susp∙ (typ (Ω (Susp∙ (typ X))))
triangle⊴ X .sec = suspFun∙ (toSusp X)
triangle⊴ X .ret = ε (Susp∙ (typ X))
triangle⊴ X .isRetract = triangle X

-- pointwise product of maps into a loop space
·Ω : (h k : A →∙ Ω B) → A →∙ Ω B
·Ω h k .fst a = fst h a ∙ fst k a
·Ω h k .snd = cong₂ _∙_ (snd h) (snd k) ∙ sym (rUnit refl)

-- co-H sum of two maps out of a suspension
⊞[_] : (A : Pointed ℓ) (f g : Susp∙ (typ A) →∙ B) → Susp∙ (typ A) →∙ B
⊞[ A ] f g = fromΩ (·Ω (hat {A = A} f) (hat {A = A} g))

-- its transpose is the pointwise product (an instance of β)
hat⊞ : (f g : Susp∙ (typ A) →∙ B)
     → hat {A = A} (⊞[ A ] f g) ≡ ·Ω (hat {A = A} f) (hat {A = A} g)
hat⊞ {A = A} f g = hatβ (·Ω (hat {A = A} f) (hat {A = A} g))
