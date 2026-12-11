# Tiled tensor-map 的类型化 API 参数接口

本接口把 CUDA13.4.2 `cuTensorMapEncodeTiled` 的类型化参数转换为既有 `TensorMap2D` 语义对象。它验证被表示的字段与布局条件，不调用 CUDA，不生成或解析 opaque 128 字节描述符。原生字节到 Hopper 原 Pre 的闭环仍未完成；当前原生输入证书仍覆盖九个 Kernel。

## 文件与证明流程

| 文件 | 作用 |
| --- | --- |
| [Frontend/TensorMapArguments.lean](../Frontend/TensorMapArguments.lean) | 公共参数结构、Driver 枚举解码、支持范围检查、语义对象构造及成功结果的 valid 证明。 |
| [HopperMatmulParam/TensorMapArgumentsProof.lean](../Kernels/HopperMatmulParam/TensorMapArgumentsProof.lean) | 本 Kernel 的 A/B 参数构造，以及原 Pre 下的两个转换定理和设备参数别名地址对齐证明。 |
| [TensorMap.lean](../Common/PTX/Base/Layouts/TensorMap.lean) | 原有语义描述符、布局合法性、坐标取源、传输大小和 shared swizzle；运行语义保持。 |
| [检查记录](../References/hopper-tensormap-arguments-check.json) | 上述入口的源码依赖闭包与实际 Lean 检查范围。 |

```text
无符号 API 字段 → checkedHeader → candidate → TensorMap2D.valid → lower
                                           ↓
原 Hopper Pre → A/B 参数转换为原 aMap/bMap → 既有 TMA/WGMMA 证明
```

`lower_valid` 对任意成功转换证明原 map.valid；非 rank2 的参数由 `rank_rejected` 明确拒绝。格式转换、interleave、OOB-NaN、未表示枚举及非法布局不会默认为有效。

## 类型、单位和接受范围

参数结构保留 API 宽度：rank、枚举、boxDim、elementStrides 为无符号32位；globalDim 和 globalStride 为无符号64位；地址按当前64位源接口表示。globalDim/boxDim 使用元素数，globalStride 使用字节，elementStrides 使用元素步长。无符号转换不会默默截断任意 Lean 自然数；Hopper 定理从原坐标范围证明其构造不发生截断。

当前仅接受 rank2、非交错、零 OOB fill；支持原模型的 byte-sized 非转换类型。tf32、FTZ 转换、packed sub-byte 类型、其他 rank、interleave、OOB-NaN 和新增 swizzle 原子模式明确拒绝。维度0的 elementStride 先检查1..8，然后按非交错 API 规则忽略；维度1保留原 stepY，传输行数为 ceil(boxHeight/stepY)。L2 promotion 检查0..3，它是缓存提示，不改变当前功能性字节值语义。

Driver 枚举与 PTX 描述符字段应分别解释。例如 Driver dtype6 是 f16、dtype9 是 bf16；Driver swizzle1 是32B。它们不能直接当作 `tensormap.replace` 或 WGMMA 描述符位字段。WGMMA 的 start/leading/stride 字段仍按既有16字节单位解码。

## Hopper 专用结果

令 K=16T，原 Pre 仍为 T≥2 及 Kernel.lean 的全部原条件：

| 参数 | A | B |
| --- | --- | --- |
| dataType/rank | f16 / 2 | f16 / 2 |
| globalDim | [K,64] | [K,8] |
| globalStride | 2K 字节 | 2K 字节 |
| boxDim | [16,64] | [16,8] |
| elementStrides | [1,1] | [1,1] |
| interleave/swizzle/OOB | none / 32B / zero | none / 32B / zero |

`a_arguments_lower` 与 `b_arguments_lower` 量化任意满足原 Pre 的参数、初始内存和 A/B 矩阵，结论分别为 lower=.ok(aMap p) 和 lower=.ok(bMap p)。布局合法性复用本 Kernel 已有的 a_map_valid/b_map_valid，不增加正确 Oracle、输出或额外坐标假设。

`parameter_descriptor_addresses_aligned` 证明 device ABI 参数别名的 base 和 base+128 均为64字节对齐。这两个地址属于 GPU 参数窗口；它们不是 CUDA host 输出对象的地址，不能替代实际 host 对象的分配和对齐义务。

## 仍需建立的对应

固定 [CUDA13.4.2 Tiled API 文档](https://docs.nvidia.com/cuda/archive/13.4.2/cuda-driver-api/cuda_driver_api/group__CUDA__TENSOR__MEMORY.html) 规定了上述字段要求，并将 tensor-map 定义为 opaque 对象。API 输出 host 对象须64字节对齐，接口需要支持的设备和有效驱动上下文。这些调用环境、实际128字节编码与符号对象的对应、上传/按值传参、可变 global tensor-map 的 proxy 发布和跨启动历史仍需验证。本参数转换成功不等于 CUDA_SUCCESS，也不等于硬件执行认证。

[独立第三方 reverse-engineered encoder](https://github.com/reed-lau/cute-gemm/blob/37f3a01eeef7ac7f404343b2cc67e8f0c21018f2/tma-desc/cuTensorMapEncodeTiled_impl.h) 只作静态参考，未复制或执行。其比较程序在 CUDA 编码失败时会返回成功退出码，因此不能把退出码0视为比较通过；没有实际对比输出和明确授权依据时，不将它当作可信编码实现。
