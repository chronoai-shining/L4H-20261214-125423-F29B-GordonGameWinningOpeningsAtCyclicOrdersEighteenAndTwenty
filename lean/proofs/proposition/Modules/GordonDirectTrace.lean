import GordonScanTrace

namespace GordonCertificate

def checkDirect (order : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool → ℕ → Option ℕ :=
  checkScan order

theorem checkDirect_sound (order fuel current visited used : ℕ) (wanted : Bool)
    (code rest : ℕ)
    (h : checkDirect order fuel current visited used wanted code = some rest) :
    Checked order fuel current visited used wanted :=
  checkScan_sound order fuel current visited used wanted code rest h

end GordonCertificate
