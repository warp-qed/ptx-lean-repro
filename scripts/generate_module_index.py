from pathlib import Path
import json,re,hashlib,posixpath,argparse
ROOT=Path(__file__).resolve().parents[1]
SOURCE_ROOTS=('Common','Frontend','Kernels','cutlass','Tests')
ROOT_FILES=('Common.lean','Frontend.lean','Kernels.lean','cutlass.lean','Tests.lean','Audit.lean')
def imports(path):
 deps=[]
 for line in path.read_text(encoding='utf-8').splitlines():
  match=re.match(r'^(?:(?:public|private) )?import +(.*)$',line)
  if match:deps.extend(match[1].split('--',1)[0].split())
 return deps

def layer(module):
 if module=='Common.PTX' or module.startswith('Common.PTX.'):return 'model'
 if module=='Common.Proof' or module.startswith('Common.Proof.'):return 'shared_proof'
 if module.startswith('Common'):return 'shared_mathematics'
 if module.startswith('Frontend'):return 'frontend'
 if module.startswith('Kernels'):return 'kernel'
 if module=='cutlass' or module.startswith('cutlass.'):return 'cutlass'
 if module.startswith('Tests'):return 'test'
 return 'audit'


CATEGORY_GUIDES = {
 'Common/PTX': {
  'Base':'值、字节编解码、地址、作用域和启动参数；理解运行状态前先查这里。',
  'Base/Layouts':'矩阵 fragment、tensor-map、WGMMA 描述符与 shared-memory 布局的数学表示。',
  'Syntax':'公共指令及操作数类型，并明确哪些指令形式允许进入统一模型。',
  'Execution':'从启动配置和线程状态出发执行指令；这里连接 step、run 和实际事件。',
  'Semantics':'各种指令的局部求值：计算寄存器结果、访存动作和协议事件。',
  'Events':'实际事件的数据结构；后续字节图和关系都引用这些事件。',
  'MemoryModel':'由执行生成字节图，组合组件约束，并以准入加组件约束定义最终 Consistent。',
  'MemoryModel/Relations':'po、通信、因果、proxy 和 WGMMA 顺序等关系及其基础条件。',
  'MemoryModel/Axioms':'值一致、coherence、atomicity 等内存约束；具体保护条件由源码给出。',
  'MemoryModel/Protocols':'barrier、异步复制、mbarrier、TMA 和矩阵集体指令的完成及同步协议。',
  'Observation':'线程完成、API 完成同步与最终内存读取；Post 检查这里得到的结果。',
  'Composition':'顺序启动、原始共同历史及统一一致性；阶段契约与共同图证书各自列明适用范围。'},
 'Common/Proof': {
  'Composition':'按启动投影协议视图、复用集体约束，并保持共同图的执行和内存性质。',
  'Correspondence':'用独立表达比较当前模型和规范条款；Specification 给出比较对象，Correspondence 给出适用范围内的推导。',
  'Execution/Trace':'实际 run 的 PC、时钟、事件索引、源码身份和程序身份性质。',
  'Execution/State':'状态、寄存器读写、frame、控制事件与启动归属等运行性质。',
  'Execution/Memory':'实际 load/store、固定参数、普通输入、字节宽度和事件来源的推导。',
  'Execution/Collectives':'复制、barrier、mbarrier、TMA、ldmatrix、MMA 和 WGMMA 的实际事件及数据来源推导。',
  'Relations':'从既有通信、cause、scope 和 proxy 条件推导顺序、读源排除及 race 性质。',
  'Values':'有限数值、编码、16 位规范化、实数转换与 swizzle 范围的数学引理。',
  'Observation':'实际前缀与 Observer 读取区间性质；用于从输出写入推导最终内存。',
  'Witness':'构造合法关系、次序及协议匹配时所需的通用编号/排名引理。'}
}
CORE_ROLES = {
 "PlainAcquireReleaseRules":"普通内存事件保留真实 release/acquire 通信时，将完整 base/cause 投影到普通关系，并推导具体见证的前向性",
 "ForwardSingleWriterCandidateRules":"以实际唯一写入、逐读载荷和前向关系组装原22项完整一致性候选，允许真实 release/acquire",
}
for _line in """
TensorMapReplaceFacetRules:完整128B弱读写事件的来源、内部程序序及原法则下的后续写源排除
Address:地址空间、分配身份、字节位置与地址映射
Codec:标量与符号字节之间的编码和解码
Finite:有限字节/位向量的基础表示
FixedTensorMapInput:固定 tensor-map 输入表示
NativeFloatInput:原生有限浮点输入到数学数值的转换
Packing:向量或寄存器分量的打包表示
ParameterAddress:固定入口参数地址与别名解析
ParameterImageRules:固定参数映像的构造性质
ParameterInput:入口参数映像和直接读取接口
ParameterInputRules:参数输入读取与映像之间的基础性质
ParameterTensorMapInput:按值 tensor-map 参数的输入表示
RealFunctions:数学实数函数和数值计算抽象
Scope:GPU 作用域与线程/CTA 关系
Value:寄存器值、类型、符号字节和 Oracle 回答类型
MmaFragments:MMA 寄存器 fragment 的坐标表示
Swizzle:shared-memory 地址 swizzle 变换
TensorMap:tensor-map 的数学描述与地址计算
WgmmaDescriptor:WGMMA shared-memory 描述符字段与解码
WgmmaFragments:WGMMA 累加器 fragment 布局
WgmmaLayout:WGMMA shared-memory 地址布局
WgmmaMatrices:WGMMA 矩阵形状和数值组织
WgmmaOperandMap:WGMMA 操作数坐标到地址的映射
ProtocolView:共同历史图的按启动协议视图
Sequential:顺序 Kernel 的执行和契约组合结构
SequentialEntryProtocol:顺序启动入口协议和支持条件
SequentialTrace:阶段契约历史与原始 trace 的证书、完成及直接交接转换桥
SequentialTraceAPIRules:顺序历史的 API 控制边性质
SequentialTraceGraph:顺序历史到公共事件图/字节图的连接
SequentialTraceIndexRules:历史事件的共享编号与反向查找
SequentialTraceRules:历史事件和各启动来源之间的基础性质
Event:访存、控制、同步和集体事件类型
Execution:线程有限运行、候选执行和原始执行图
Launch:程序、启动几何、初始内存和线程坐标
Machine:线程状态、机器错误及 Oracle 读取接口
RegisterAccess:指令使用/写入寄存器的表示
RegisterMemory:寄存器读取和更新的公共操作
Unified:统一 step/run 及各指令局部求值器的连接
ByteGraph:把实际执行访问展开为字节级图
ComponentConsistency:同一候选、同一见证下的 22 项组件约束
Consistency:准入检查与组件约束组成的最终 Consistent
MemoryAxioms:字节内存公理及其适用保护
MemoryLaws:内存约束供模型构造使用的基础法则
Communication:rf/co/fr 等通信关系
CopyAwareCausality:带复制和完成机制的因果关系
Ordering:基础顺序与同步关系
ProxyOrdering:proxy fence 与跨 proxy 的顺序路径
Relations:关系、闭包及组合的基础工具
RelationWellFormed:关系端点与见证的良构条件
WgmmaOrdering:WGMMA 访问及完成的顺序关系
AsyncGroups:异步提交组和等待约束
Barrier:CTA barrier 的匹配与同步
BulkCompletion:bulk copy 完成与读完成协议
CopyMBarrierProtocol:异步复制与 mbarrier 的联合协议
CopyOrdering:复制动作与访问的顺序要求
LdMatrixProtocol:ldmatrix 线程供应者与集体匹配约束
MBarrierCounts:mbarrier 计数和 transaction 预算
MBarrierLife:mbarrier 生命周期及阶段
MBarrierProtocol:mbarrier 初始化、到达与等待的联合约束
MmaProtocol:MMA 集体参与和数据约束
TmaCompletion:TMA 搬运和完成约束
WgmmaControl:WGMMA issue/commit/wait 控制结构
WgmmaProtocol:WGMMA 联合协议条件
WgmmaProtocolCore:WGMMA 协议的基础组成
WgmmaRegisters:WGMMA 寄存器使用和同步条件
Completion:线程退出与完成条件
Observation:Observer 事件、观察执行和最终内存
Instruction:公共指令和操作数表示
Admission:支持形式、目标和协议的明确准入/拒绝
""".strip().splitlines():
 _key,_value=_line.split(':',1);CORE_ROLES[_key]=_value

CORE_ROLES.update({'TensorMapSourceProtocol':'公共TMA实际输入来源、合法描述符存储及完整事件构造的源协议；不指定期望map或读值', 'SequentialStage':'单次启动输入、原契约计划和共同流控制准入','SequentialTraceCore':'未筛选的逐启动候选、实际输入、全局事件与 API 边','SequentialMemoryAdmission':'资源所有权、私有/持久生命周期及实际 Observer 输入交接准入','ExecutionContext':'单启动和原始共同历史的统一一致性输入域','SequentialMemory':'共同历史的分配身份、存活区间与实际初始化来源','SequentialMemoryGraph':'把分配和初始映像接到原公共图，并显式要求实际访问覆盖'})

def declaration_examples(path):
 text=path.read_text(encoding='utf-8')
 names=re.findall(r'(?m)^(?:(?:private|protected|noncomputable) +)*(?:def|abbrev|structure|inductive|theorem) +([A-Za-z_][A-Za-z0-9_.]*)',text)
 return '、'.join('`'+n+'`' for n in list(dict.fromkeys(names))[:3]) or '见文件中的命名空间与实例'

PROOF_ROLES = {'TensorMapSourceProtocolRules':'从任意成功TMA调用证明参数/普通输入query、128B足迹及合法存储与实际事件来源', 'SequentialTensorMapSourceRules':'把对任意状态和Oracle的公共TMA来源定理接入顺序stage的通用源能力', 'ProxyMeasureRules': '从既有完整 alias/proxy/同步路径推导严格索引度量；不生成新因果边、不添加模型公理', 'SequentialSnapshotEvidenceRules': '从实际快照的构造证据推导共同图事件分类、归属及无 release；不推断局部内存法则', 'SequentialPlainProtocolRules': '保持全部实际内存记录的逐启动协议视图与普通事件性质', 'SequentialProgramIdentityRules': '由真实快照程序点和互异启动归属证明共同程序点唯一性', 'SequentialHistoryOrderRules': '将实际局部程序顺序通过共同索引提升，不从列表先后创造因果边', 'SequentialCompletionOrderRules': '保留实际同启动完成边的两端与严格顺序', 'SequentialCutOrderRules': '为原实际相邻 API 和输出切面边证明严格递增索引度量', 'SequentialIndexOrderRules': '实际快照偏移与事件所属阶段的索引界；不是新增因果规则', 'SequentialPayloadTransferRules': '把每个共同读取还原到实际快照，提升真实本阶段先行写源，保留初始映像待证分支', 'SequentialWriterIntervalRules': '共同事件区间内的真实 store 与快照 store 及分配映射对应', 'SequentialPersistentPayloadRules': '从实际 Observer 导出与输入交接归纳前缀的根 W0 或先行 store 载荷', 'IndependentWriterObservationRules': '从实际候选的逐读证据推出真实 Observer 的初值或实际 store 来源', 'PlainSynchronizationOrderRules': '在实际普通事件范围对完整 base/synchronization/proxy/cause 公式证明递增，不删除未证缺席的完成分支'}

PROOF_ROLES.update({'LdMatrixExecutionRules':'把实际完整run发出的同一个ldmatrix数据记录接入统一图，不改Oracle/匹配见证', 'ScalarMatrixEventRules':'证明任意成功标量指令不能新增ldmatrix控制事件，保持已有事件来源'})

PROOF_ROLES.update({'RankedKeyOrderRules': '有限事件索引的分层 key 顺序与长度变化保持；只做编号算术，不新增 PTX 次序', 'FilteredPrefixLookupRules': '追加投影不可见的事件后，保留全部原事件 ID 的投影查找，包括前缀之外的 ID', 'MatrixProtocolLookupRules': '实际矩阵记录与 po 相等时迁移全部 MMA/ldmatrix 协议字段，保留结果与源约束', 'BarrierProtocolLookupRules': '保留实际到达/返回/退出与 po 时迁移完整 CTA barrier、退出豁免和命名参与计数', 'NonObserverProjectionRules': '仅用于证明的非 Observer 事件投影及查找反射；完整观察图仍用于一致性验证', 'AsyncProtocolLookupRules': '把实际异步 issue 记录查找转成同一事件投影，用于保持原异步身份约束'})

PROOF_ROLES.update({'AsyncWaitLookupRules': '异步等待记录的同一事件投影；用于保持实际等待协议，不改变运行模型', 'FilteredRangePrefixRules': '后缀不能满足谓词时有限历史计数保持；用于真实提交组计数'})

def module_role(entry,category,directory):
 stem=Path(entry['path']).stem
 if stem=='TensorMapReplace':return '整个128B弱描述符的global-address字段更新、空间/写保护检查及真实读写事件'
 if stem=='TensorMapReplaceDataRules':return '实际旧描述符/替换操作数来源、字段保持、字节载荷和精确状态变化'
 if stem=='TensorMapReplaceEventRules':return '描述符更新的分配/合法性、事件启动归属、前缀保持和无隐式proxy fence'
 if stem in PROOF_ROLES:return PROOF_ROLES[stem]
 if stem=='SequentialMemoryOrderingRules':return '实际事件重编号、线程/启动完成与任意相邻/非相邻阶段 base 路径，以及只读竞争排除'
 if stem=='ShuffleProtocolSpecification':return '直接实际 shuffle 事件、成员就绪、代际、退出豁免和独立 ISA 选值表达'
 if stem=='ShuffleProtocolCorrespondence':return '完整匹配字段的双向对应，保持各 lane 控制字独立并连接同一 single/stream 候选'
 if stem=='ShuffleRendezvousRules':return '从成员就绪及唯一性构造真实同限定符 peer，排除退出豁免并推出所选来源输入；保持同一统一候选'
 if stem=='LdMatrixProtocolCorrespondence':return '实际warp控制/供应者及六项匹配条件双向比较，推导真实2B弱读取并连接同一single/stream见证'
 if stem=='MmaProtocolCorrespondence':return '实际warp与五项匹配条件双向比较，从任意实际输入构造矩阵，非空洞地比较原结果与ISA坐标乘加'
 if stem=='MBarrierSyncSpecification':return '直接展开mbarrier更新/成功等待的release/acquire及双方作用域，保留原对象、epoch和阶段观察'
 if stem=='MBarrierSyncCorrespondence':return '双向比较实际mbarrier同步/完成范围，从原协议推导共同物理对象和限定符合法性'
 if stem=='MBarrierSyncContextRules':return '把mbarrier同步对应接入同一single/stream的22项见证与实际base，不新增数据可见性假设'
 if stem=='WgmmaProtocolSpecification':return '实际WGMMA issue/控制/源读取事件、128lane匹配与七项group/source和三项控制规则表达'
 if stem=='WgmmaProtocolCorrespondence':return '逐字段双向核对WGMMA匹配、真实异步身份及带payload的shared输入绑定'
 if stem=='WgmmaProtocolContextRules':return '整组协议对应接入同一22项single/stream见证，保留全部矩阵结果同步保护'
 if stem=='WgmmaProtocolExecutionRules':return '从真实完整run恢复实际issue/匹配和下一状态目的寄存器，连接有条件矩阵结果'
 if stem=='WgmmaRegisterSpecification':return '直接实际run/tick寄存器前缀、A/累加器保护、同形状链及真实首个提交/空组计数表达'
 if stem=='WgmmaRegisterCorrespondence':return '双向核对WGMMA寄存器fence/wait安全，连接真实源码和动态指令时钟'
 if stem=='WgmmaRegisterContextRules':return '把实际寄存器与完成组条件接到同一22项single/stream结果规则，保留输入和noMixed保护'
 if stem=='WgmmaFragmentSpecification':return '任意N的WGMMA累加器分段坐标与固定A片段坐标，对应原带符号矩阵乘加表达'
 if stem=='WgmmaResultCorrespondence':return '从实际输入构造A/B/C以排除空洞，双向比较矩阵结果并保留同一22项见证及完整同步guard'
 if stem=='WgmmaMnTileLayoutCorrespondence':return 'MN-major任意LBO/SBO及MN/K双外层坐标的八行原子布局，连接完整实际TMA复制中的写入与WGMMA读取footprint'
 if stem=='WgmmaMnTmaLayoutCorrespondence':return 'MN-major 满swizzle行宽布局的坐标交换与字节偏移，连接实际TMA写入和WGMMA转置读取的完整footprint'
 if stem=='WgmmaTmaLayoutCorrespondence':return '比较TMA绝对swizzle与WGMMA图案相位，推导行主序匹配条件并连接实际生产者写入/消费者读取footprint'
 if stem=='UnifiedProxyCausalityContextRules':return '从实际单启动/顺序历史推出proxy-fence来源，逐字节连接同一22项见证、split-facet通信及原整组内存保护'
 if stem=='OrdinaryAcquireReleaseSpecification':return '用实际内存/fence字段、完整虚拟区间和proxy表达三类普通release/acquire模式'
 if stem=='OrdinaryAcquireReleaseCorrespondence':return '逐模式双向核对，推导po下道德强与选中完整区间/proxy条件的对应'
 if stem=='OrdinaryAcquireReleaseContextRules':return '从单启动/真实顺序快照推导内存形状，连接同一22项见证的split-facet通信与原base闭包'
 if stem=='FullCTABarrierSpecification':return '论文 full-CTA 的直接实际事件、代际、退出豁免、SW 与完整核心规则表达'
 if stem=='FullCTABarrierCorrespondence':return '省略计数范围的双向 barrier 规则对应，并连接同一 single/stream 候选见证'
 if stem=='BulkElementSpecification':return '实际 relaxed.b128 chunk 的16字节自然对齐、scope/async proxy及公共强读写分类'
 if stem=='ForwardSingleWriterSourceRules':return '按实际读取身份选择已先行的唯一写源或 W0，保留全部访问/映像，并由实际载荷与顺序证据证明原内存字段；不是最终 Consistent 证书'
 if stem=='SequentialProgramPointRules':return '把同一共同图的无条件程序点唯一性投影到实际子执行；不投影受保护内存法则或假定局部 Consistent'
 if stem=='ScalarMemoryThreadRules':return '从实际事件记录与程序点线程身份恢复写事件所在的真实线程事件列表'
 if stem=='ScalarMemoryStartRules':return '从实际标量执行推导内存与完成晚于初始 threadStart，保留真实入口事件'
 if stem=='SequentialTraceBoundaryRules':return '实际索引到完整启动/候选的来源、相邻 global 输入交接与终端 Observer 对齐'
 if stem=='ExecutionContextRules':return '单启动定义保持、共同 API 基础因果与原 completion/proxy 规则连接'
 if stem=='SequentialMemoryAdmissionRules':return '资源准入推导、实际 Observer 字节导出与持久输入前缀交接'
 if stem=='SequentialMemoryRules':return '初始化来源、分配非坍缩、地址重映射及单启动恒等桥接'
 if stem=='SequentialMemoryGraphRules':return '实际历史访问/写源保持、访问覆盖和原 ValueAgreement 的初始化读源推导'
 if directory=='Common/PTX':
  if stem in CORE_ROLES:return CORE_ROLES[stem]
  types={'AsyncTypes':'异步操作','LdMatrixTypes':'ldmatrix','MBarrierTypes':'mbarrier','MmaTypes':'MMA','ShuffleTypes':'warp shuffle','SpecialRegisterTypes':'特殊寄存器','WgmmaTypes':'WGMMA'}
  if stem in types:return types[stem]+'的公共参数和操作类型'
  local={'AddressConversion':'地址空间转换','Addressing':'访存地址解析','Arithmetic':'标量算术','AsyncCopy':'cp.async','Atomic':'原子读改写','BulkCopy':'bulk copy','CopyMBarrier':'复制与 mbarrier 操作','CvtaParam':'参数地址转换','IntegerConversion':'整数转换','LdMatrixMachine':'ldmatrix','MBarrierMachine':'mbarrier','Memory':'普通访存','MmaMachine':'MMA','ProxyFenceMachine':'proxy fence','RealConversion':'实数转换','Shuffle':'warp shuffle','SpecialRegisters':'特殊寄存器','Tma2D':'二维 TMA','VectorMemory':'向量访存','WgmmaMachine':'WGMMA'}
  if stem in local:return local[stem]+'的局部求值与事件生成'
  raise ValueError('Missing public model description: '+stem)
 family=next((text for key,text in [('Wgmma','WGMMA'),('Tma','TMA'),('TensorMap','tensor-map'),('Tensormap','tensormap fence'),('MBarrier','mbarrier'),('LdMatrix','ldmatrix'),('Mma','MMA'),('CpAsync','cp.async'),('Bulk','bulk copy'),('Barrier','barrier'),('Async','异步操作'),('Parameter','入口参数'),('Integer16','16 位整数'),('Real','实数'),('Vector','向量访存'),('Scalar','标量执行'),('Proxy','proxy'),('ProtocolView','按启动协议视图')] if key in stem),'本目录主题')
 details=[label for needle,label in [('AddressIndexed','地址索引'),('Collective','集体协议'),('Canonical','标准坐标/布局'),('PatternPhase','地址图案相位'),('SharedRead','共享读取'),('ReadCompletion','读取完成'),('RegisterBacking','寄存器 backing'),('InputBinding','实际输入绑定'),('Operand','操作数'),('Ownership','归属'),('Origin','事件来源'),('Source','来源身份'),('Slot','槽位'),('Generation','轮次/代次'),('Projection','投影'),('Frame','未修改部分保持'),('Count','计数'),('Transaction','事务预算'),('Life','生命周期'),('Width','访问宽度'),('WellFormed','良构条件'),('Clock','指令时钟'),('PC','程序计数器'),('Index','事件索引'),('Rank','见证次序'),('Ordinal','来源序号'),('Race','race 条件'),('Coherence','coherence'),('Atomicity','原子性'),('SCPerLocation','逐位置 SC'),('Causality','因果关系'),('Cause','因果端点/路径'),('Communication','通信关系'),('Conflict','访问冲突'),('Strength','强度/作用域'),('Memory','字节内存'),('Read','读取'),('Write','写入'),('Data','数据值'),('Input','输入'),('Event','实际事件'),('Identity','身份保持'),('Shape','访问形状'),('Access','实际访问'),('Control','控制记录'),('Record','协议记录'),('Register','寄存器使用'),('Group','提交组'),('Execution','实际执行'),('Masking','数值掩码'),('Conversion','数值转换'),('Sum','有限和'),('Codec','编解码长度'),('Swizzle','swizzle 范围'),('Finite','有限值'),('Perturbation','位向量扰动'),('Interval','读取区间'),('Prefix','执行前缀'),('Boundary','边界'),('Ordering','顺序关系'),('Order','顺序关系'),('Wait','等待'),('Path','关系路径'),('Proxy','proxy 条件'),('Plain','普通事件'),('IndependentWriter','独立写入者'),('Unified','统一执行器'),('FixedInput','固定输入'),('Observer','最终观察'),('Run','有限运行')] if needle in stem and not (needle=='Index' and 'AddressIndexed' in stem)]
 detail='、'.join(list(dict.fromkeys(details))[:2]) or '基础性质'
 return ('' if family=='本目录主题' else family+'：')+detail+('的规范表达与对应推导' if category=='Correspondence' else '的通用推导')

def generate():
 inventory=json.loads((ROOT/'References/model-inventory.json').read_text(encoding='utf-8'))
 files=[p for d in SOURCE_ROOTS for p in (ROOT/d).rglob('*.lean')]+[ROOT/n for n in ROOT_FILES]
 entries={}
 for path in files:
  relative=path.relative_to(ROOT).as_posix();module='.'.join(Path(relative).with_suffix('').parts)
  entries[module]={'module':module,'path':relative,'imports':imports(path),'source_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'layer':layer(module)}
 reachable=set()
 def visit(module):
  if module in reachable or module not in entries:return
  reachable.add(module)
  for dep in entries[module]['imports']:visit(dep)
 for module in inventory['runtime_roots']:visit(module)
 for module,entry in entries.items():entry['runtime_root_reachable']=module in reachable
 assert not any(e['runtime_root_reachable'] and e['layer']=='shared_proof' for e in entries.values())
 inventory['modules']=[entries[m] for m in sorted(entries)]
 inventory['scope']='Current module paths, imports, source hashes and architectural layers; source indexing and runtime reachability do not certify semantics'
 output={'References/model-inventory.json':json.dumps(inventory,ensure_ascii=False,indent=2)+'\n'}
 descriptions={
  'Common/PTX':('# 公共 PTX 模型','这里定义公共程序、局部执行、事件图和一致性。构造定义所需的底层安全引理可以与定义同处；使用侧的共享推导放在 [Common/Proof](../Proof/README.md)。目录归属不表示已接入最终 Consistent；具体接入与限制见 [状态](../../Docs/STATUS.md)。'),
  'Common/Proof':('# 公共证明引理','这里放所有 Kernel 可复用、且不包含固定 Kernel 布局或规约的推导。模型定义来自 [Common/PTX](../PTX/README.md)。Correspondence 中的替代表达和双向证明用于语义审核，不是第二套执行器或一致性公理。')}
 for directory,(title,intro) in descriptions.items():
  groups={}
  for entry in entries.values():
   if entry['path'].startswith(directory+'/'):
    category=posixpath.dirname(entry['path'][len(directory)+1:]) or '入口'
    groups.setdefault(category,[]).append(entry)
  lines=[title,'',intro,'','本索引由 `scripts/generate_module_index.py` 从实际文件生成；统一结构检查验证其同步状态。','']
  lines+=['## 文件与目录导读','','目录先说明证明流程中的作用；每个文件再列用途和真实 Lean 声明，便于从文档定位到代码。','','| 子目录 | 内容与阅读目的 |','| --- | --- |']
  for category in sorted(groups):
   lines.append('| ['+category+'/]('+category+'/) | '+CATEGORY_GUIDES[directory][category]+' |')
  lines+=['','建议先看 `Syntax → Execution → Events → MemoryModel → Observation`，再按需要查布局、组合和共享引理。' if directory=='Common/PTX' else '建议从具体 Kernel 的 Proof/Certificate 反向查所需引理；不必顺序读完全部证明文件。','']
  for category,group in sorted(groups.items()):
   lines+=['## '+category,'',CATEGORY_GUIDES[directory][category],'','| 文件 | 用途 | 源码声明示例 |','| --- | --- | --- |']
   for entry in sorted(group,key=lambda x:x['path']):
    relative=posixpath.relpath(entry['path'],directory)
    lines.append('| ['+Path(entry['path']).name+']('+relative+') | '+module_role(entry,category,directory)+' | '+declaration_examples(ROOT/entry['path'])+' |')
   lines.append('')
  output[directory+'/README.md']='\n'.join(lines)
 return output

def main():
 parser=argparse.ArgumentParser(description='Generate/check current source layers and module navigation, without running Lean.')
 parser.add_argument('--check',action='store_true');args=parser.parse_args();output=generate();stale=[]
 for name,text in output.items():
  path=ROOT/name
  if args.check:
   if not path.is_file() or path.read_text(encoding='utf-8')!=text:stale.append(name)
  else:path.parent.mkdir(parents=True,exist_ok=True);path.write_text(text,encoding='utf-8',newline='\n')
 if stale:raise SystemExit('Stale module inventory/navigation: '+', '.join(stale))
 print('Current module inventory and model/proof navigation: '+('match' if args.check else 'generated'))
if __name__=='__main__':main()
