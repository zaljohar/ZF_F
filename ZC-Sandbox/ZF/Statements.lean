import ZF.Interface
import ZF.QuoteClosed
import ZF.Quote

namespace ZF.Code
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
def conSentence : Sentence ConNF := by reify_fo
def internalSentence : Sentence InternalModel := by reify_fo
theorem con_closed : conSentence.form.Closed := by check_fo_closed
theorem internal_closed : internalSentence.form.Closed := by check_fo_closed
end ZF.Code
